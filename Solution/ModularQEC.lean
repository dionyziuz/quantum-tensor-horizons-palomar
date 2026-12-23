module

public import Solution.Defs
public import Solution.Horizons

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

@[expose] public section

namespace QTH

lemma c1_first_law_deriv_eq
    (K S : ℝ → ℝ) (K' S' : ℝ)
    (hK : HasDerivAt K K' 0) (hS : HasDerivAt S S' 0)
    (hge : ∀ s : ℝ, S s - S 0 ≤ K s - K 0) :
    K' = S' := by
  have hg0 : (fun s => (K s - K 0) - (S s - S 0)) 0 = 0 := by simp
  have hg_nonneg : ∀ s : ℝ, 0 ≤ (fun s => (K s - K 0) - (S s - S 0)) s := by
    intro s
    linarith [hge s]
  have hg_min : IsLocalMin (fun s => (K s - K 0) - (S s - S 0)) 0 := by
    filter_upwards with x
    simp only [hg0]
    exact hg_nonneg x
  have hg_deriv : HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) (K' - S') 0 := by
    have h1 : HasDerivAt (fun s => K s - K 0) K' 0 := by
      have h2 : HasDerivAt (fun _ : ℝ => K 0) 0 0 := hasDerivAt_const (0 : ℝ) (K 0)
      convert hK.sub h2 using 1 <;> simp
    have h2 : HasDerivAt (fun s => S s - S 0) S' 0 := by
      have h3 : HasDerivAt (fun _ : ℝ => S 0) 0 0 := hasDerivAt_const (0 : ℝ) (S 0)
      convert hS.sub h3 using 1 <;> simp
    convert h1.sub h2 using 1 <;> simp
  have hzero : K' - S' = 0 := hg_min.hasDerivAt_eq_zero hg_deriv
  linarith

lemma c2_gibbs_strict_ineq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < x * Real.log (x / y) := by
  have hyx : 0 < y / x := div_pos hy hx
  have hne' : y / x ≠ 1 := by
    intro h
    apply hne
    field_simp at h
    linarith
  have hlog : Real.log (y / x) < y / x - 1 :=
    Real.log_lt_sub_one_of_pos hyx hne'
  have hlog' : Real.log (x / y) = -Real.log (y / x) := by
    rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']
    ring
  have h1 : 1 - y / x < Real.log (x / y) := by linarith
  have h2 : x * (1 - y / x) = x - y := by
    field_simp
  calc
    x - y = x * (1 - y / x) := by rw [h2]
    _ < x * Real.log (x / y) := mul_lt_mul_of_pos_left h1 hx

lemma c2_binEntropy_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binEntropy (Real.log ((1 - p) / p)) p := by
  have hnp : (1 - p : ℝ) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log p + 1) p := by
    have h2 : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
    have h3 : HasDerivAt (fun x : ℝ => Real.log x) (1 / p) p := by
      have := Real.hasDerivAt_log (by linarith : p ≠ 0)
      convert this using 1
      field_simp
    have h4 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log p + p * (1 / p)) p :=
      HasDerivAt.mul h2 h3
    convert h4 using 1
    field_simp
  have h5 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - p) + 1)) p := by
    have h6 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) p :=
      (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
    have h7 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 / (1 - p)) * (0 - 1)) p := by
      have h8 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) p :=
        (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
      have h9 : HasDerivAt (fun x : ℝ => Real.log x) (1 / (1 - p)) (1 - p) := by
        have := Real.hasDerivAt_log hnp
        convert this using 1
        field_simp
      exact HasDerivAt.comp p h9 h8
    have h11 : HasDerivAt (fun x : ℝ => ((1 : ℝ) - x) * Real.log ((1 : ℝ) - x))
        ((0 - 1) * Real.log ((1 : ℝ) - p) + ((1 : ℝ) - p) * ((1 / (1 - p)) * (0 - 1))) p :=
      HasDerivAt.mul h6 h7
    convert h11 using 1
    field_simp
    ring
  have h12 : HasDerivAt (fun x : ℝ => x * Real.log x + (1 - x) * Real.log (1 - x))
      (Real.log p + 1 + (-(Real.log (1 - p) + 1))) p :=
    HasDerivAt.add h1 h5
  have h13 : HasDerivAt binEntropy (-(Real.log p + 1 + (-(Real.log (1 - p) + 1)))) p := by
    have h14 : binEntropy = fun x : ℝ => -(x * Real.log x + (1 - x) * Real.log (1 - x)) := by
      funext x
      rfl
    rw [h14]
    exact HasDerivAt.neg h12
  have h15 : Real.log ((1 - p) / p) = -(Real.log p + 1 + (-(Real.log (1 - p) + 1))) := by
    have h16 : Real.log ((1 - p) / p) = Real.log (1 - p) - Real.log p :=
      Real.log_div (by linarith) (by linarith)
    linarith
  rw [h15]
  exact h13

lemma c4_binEntropy_le_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntropy p ≤ Real.log 2 := by
  by_cases hp : p = 1 / 2
  · subst hp
    have h2 : Real.log ((1 / 2 : ℝ)) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have h3 : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      have h4 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h4, h2]
    simp only [binEntropy, h2, h3]
    linarith
  · have h1 : p - 1 / 2 < p * Real.log (p / (1 / 2)) :=
      c2_gibbs_strict_ineq hp0 (by norm_num) hp
    have h2 : (1 - p) - 1 / 2 < (1 - p) * Real.log ((1 - p) / (1 / 2)) :=
      c2_gibbs_strict_ineq (by linarith) (by norm_num) (by
        intro h; apply hp; linarith)
    have h3 : Real.log (p / (1 / 2 : ℝ)) = Real.log p + Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
      have h4 : Real.log ((1 / 2 : ℝ)) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      linarith
    have h4 : Real.log ((1 - p) / (1 / 2 : ℝ)) = Real.log (1 - p) + Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
      have h5 : Real.log ((1 / 2 : ℝ)) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      linarith
    simp only [binEntropy]
    nlinarith

lemma c4_log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

lemma c4_target_10_exact :
    (∀ (K S : ℝ → ℝ) (K' S' : ℝ),
        HasDerivAt K K' 0 → HasDerivAt S S' 0 →
        (∀ s : ℝ, S s - S 0 ≤ K s - K 0) →
        S' = K' ∧ HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) 0 0) ∧
    (let S := fun s : ℝ => binEntropy (1 / 3 + s)
     let K := fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3))
     let D := fun s : ℝ => K s - S s
     HasDerivAt S (Real.log 2) 0 ∧
     HasDerivAt K (Real.log 2) 0 ∧
     HasDerivAt D 0 0 ∧
     0 < Real.log 2 ∧
     HasDerivAt (fun s => Real.log ((1 / 3 + s) / (1 / 3)) - Real.log ((2 / 3 - s) / (2 / 3))) (9 / 2) 0 ∧
     (∀ s : ℝ, -1 / 3 < s ∧ s < 2 / 3 ∧ s ≠ 0 → 0 < D s)) := by
  constructor
  · intro K S K' S' hK hS hge
    have hderiv : K' = S' := c1_first_law_deriv_eq K S K' S' hK hS hge
    constructor
    · exact hderiv.symm
    · have h8 : K' - S' = 0 := by linarith
      have h7 : HasDerivAt (fun s => K s - S s - (K 0 - S 0)) 0 0 := by
        have h7' : HasDerivAt (fun s => K s - S s - (K 0 - S 0)) (K' - S') 0 :=
          HasDerivAt.sub_const (K 0 - S 0) (hK.sub hS)
        rwa [h8] at h7'
      have hfun : (fun s => (K s - K 0) - (S s - S 0)) = (fun s => K s - S s - (K 0 - S 0)) := by
        funext s
        ring
      rw [hfun]
      exact h7
  · dsimp only
    have h1 : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 3 : ℝ)
    have h2 : HasDerivAt binEntropy
        (Real.log ((1 - ((1 / 3 : ℝ) + 0)) / ((1 / 3 : ℝ) + 0))) ((1 / 3 : ℝ) + 0) :=
      c2_binEntropy_hasDerivAt (by norm_num) (by norm_num)
    have h3 : HasDerivAt (fun s : ℝ => binEntropy (1 / 3 + s))
        (Real.log ((1 - ((1 / 3 : ℝ) + 0)) / ((1 / 3 : ℝ) + 0)) * 1) 0 :=
      h2.comp 0 h1
    have h4 : Real.log ((1 - ((1 / 3 : ℝ) + 0)) / ((1 / 3 : ℝ) + 0)) * 1 = Real.log 2 := by
      have h5 : ((1 - ((1 / 3 : ℝ) + 0)) / ((1 / 3 : ℝ) + 0) : ℝ) = 2 := by norm_num
      rw [h5]
      ring
    have hS : HasDerivAt (fun s : ℝ => binEntropy (1 / 3 + s)) (Real.log 2) 0 := by
      rw [← h4]
      exact h3
    have hK : HasDerivAt
        (fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)))
        (Real.log 2) 0 := by
      have hA : HasDerivAt (fun s : ℝ => (1 / 3 + s) * Real.log (1 / 3)) (Real.log (1 / 3)) 0 := by
        have h := h1.mul_const (Real.log (1 / 3))
        rwa [one_mul] at h
      have hlin2 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) - s) (-1) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (2 / 3 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        rwa [zero_sub] at h
      have hB : HasDerivAt (fun s : ℝ => (2 / 3 - s) * Real.log (2 / 3)) (-(Real.log (2 / 3))) 0 := by
        have h := hlin2.mul_const (Real.log (2 / 3))
        rwa [neg_one_mul] at h
      have hsum : HasDerivAt
          (fun s : ℝ => (1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3))
          (Real.log (1 / 3) + -(Real.log (2 / 3))) 0 := hA.add hB
      have hder : Real.log (1 / 3) + -(Real.log (2 / 3)) = -(Real.log 2) := by
        have h31 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
          have h := Real.log_div (show (1 : ℝ) ≠ 0 by norm_num) (show (3 : ℝ) ≠ 0 by norm_num)
          rw [Real.log_one] at h
          linarith
        have h32 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
          Real.log_div (by norm_num) (by norm_num)
        rw [h31, h32]
        ring
      have hneg : HasDerivAt
          (fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)))
          (-(Real.log (1 / 3) + -(Real.log (2 / 3)))) 0 := hsum.neg
      have hder2 : -(Real.log (1 / 3) + -(Real.log (2 / 3))) = Real.log 2 := by
        rw [hder]
        ring
      rw [hder2] at hneg
      exact hneg
    have hD : HasDerivAt
        (fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)) - binEntropy (1 / 3 + s))
        0 0 := by
      have h := hK.sub hS
      have hz : Real.log 2 - Real.log 2 = 0 := by ring
      rwa [hz] at h
    have hsecond : HasDerivAt
        (fun s => Real.log ((1 / 3 + s) / (1 / 3)) - Real.log ((2 / 3 - s) / (2 / 3))) (9 / 2) 0 := by
      have hlin1 : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 / 3 : ℝ)
      have hlin2 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) - s) (-1) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (2 / 3 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        rwa [zero_sub] at h
      have hA0 : HasDerivAt (fun s : ℝ => (1 / 3 + s) / (1 / 3)) 3 0 := by
        have h := hlin1.div_const (1 / 3 : ℝ)
        have hv : (1 : ℝ) / (1 / 3) = 3 := by norm_num
        rwa [hv] at h
      have hB0 : HasDerivAt (fun s : ℝ => (2 / 3 - s) / (2 / 3)) (-(3 / 2)) 0 := by
        have h := hlin2.div_const (2 / 3 : ℝ)
        have hv : (-1 : ℝ) / (2 / 3) = -(3 / 2) := by norm_num
        rwa [hv] at h
      have hA : HasDerivAt (fun s : ℝ => Real.log ((1 / 3 + s) / (1 / 3))) 3 0 := by
        have h := hA0.log (by norm_num)
        have hv : (3 : ℝ) / ((1 / 3 + 0) / (1 / 3)) = 3 := by norm_num
        rwa [hv] at h
      have hB : HasDerivAt (fun s : ℝ => Real.log ((2 / 3 - s) / (2 / 3))) (-(3 / 2)) 0 := by
        have h := hB0.log (by norm_num)
        have hv : (-(3 / 2) : ℝ) / ((2 / 3 - 0) / (2 / 3)) = -(3 / 2) := by norm_num
        rwa [hv] at h
      have hdiff : HasDerivAt
          (fun s => Real.log ((1 / 3 + s) / (1 / 3)) - Real.log ((2 / 3 - s) / (2 / 3)))
          (3 - -(3 / 2)) 0 := hA.sub hB
      have hv : (3 : ℝ) - -(3 / 2) = 9 / 2 := by norm_num
      rwa [hv] at hdiff
    constructor
    · exact hS
    · constructor
      · exact hK
      · constructor
        · exact hD
        · constructor
          · exact c4_log_two_pos
          · constructor
            · exact hsecond
            · intro s hs
              have h4 : 0 < (1 / 3 : ℝ) + s := by linarith [hs.1]
              have h5 : 0 < (2 / 3 : ℝ) - s := by linarith [hs.2.1]
              have hbe : binEntropy (1 / 3 + s) = -(((1 / 3 + s) * Real.log (1 / 3 + s)) + ((2 / 3 - s) * Real.log (2 / 3 - s))) := by
                have h19 : (1 : ℝ) - (1 / 3 + s) = 2 / 3 - s := by ring
                simp only [binEntropy, h19]
              have hkey1 : (1 / 3 + s) - (1 / 3 : ℝ) < (1 / 3 + s) * Real.log ((1 / 3 + s) / (1 / 3)) :=
                c2_gibbs_strict_ineq h4 (by norm_num) (by
                  intro h
                  apply hs.2.2
                  linarith)
              have hkey2 : (2 / 3 - s) - (2 / 3 : ℝ) < (2 / 3 - s) * Real.log ((2 / 3 - s) / (2 / 3)) :=
                c2_gibbs_strict_ineq h5 (by norm_num) (by
                  intro h
                  apply hs.2.2
                  linarith)
              have hlog1 : Real.log ((1 / 3 + s) / (1 / 3 : ℝ)) = Real.log (1 / 3 + s) - Real.log (1 / 3) :=
                Real.log_div (by linarith) (by norm_num)
              have hlog2 : Real.log ((2 / 3 - s) / (2 / 3 : ℝ)) = Real.log (2 / 3 - s) - Real.log (2 / 3) :=
                Real.log_div (by linarith) (by norm_num)
              have hDpos : 0 < -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)) - binEntropy (1 / 3 + s) := by
                have hgoal : -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)) - binEntropy (1 / 3 + s)
                    = (1 / 3 + s) * Real.log ((1 / 3 + s) / (1 / 3)) + (2 / 3 - s) * Real.log ((2 / 3 - s) / (2 / 3)) := by
                  rw [hbe, hlog1, hlog2]
                  ring
                rw [hgoal]
                have hsum := add_lt_add hkey1 hkey2
                linarith
              exact hDpos

lemma c3_binEntropy_eq_on_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntropy p = -(p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  have _h : 0 < p ∧ p < 1 := ⟨hp0, hp1⟩
  unfold binEntropy
  ring

lemma c5_log_three_five_bounds :
    (1098 / 1000 : ℝ) < Real.log 3 ∧ Real.log 3 < 1099 / 1000 ∧
    (1609 / 1000 : ℝ) < Real.log 5 ∧ Real.log 5 < 1610 / 1000 := by
  have h2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h3hi_ineq : 12 * Real.log 3 - 19 * Real.log 2 ≤ (531441 : ℝ) / 524288 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 531441 / 524288)
    have heq : Real.log (531441 / 524288 : ℝ) = 12 * Real.log 3 - 19 * Real.log 2 := by
      have h1 : Real.log (531441 / 524288 : ℝ) = Real.log (3 ^ 12 / 2 ^ 19 : ℝ) := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    linarith
  have h3lo_ineq : 19 * Real.log 2 - 12 * Real.log 3 ≤ (524288 : ℝ) / 531441 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 524288 / 531441)
    have heq : Real.log (524288 / 531441 : ℝ) = 19 * Real.log 2 - 12 * Real.log 3 := by
      have h1 : Real.log (524288 / 531441 : ℝ) = Real.log (2 ^ 19 / 3 ^ 12 : ℝ) := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    linarith
  have h5hi_ineq : 3 * Real.log 5 - 7 * Real.log 2 ≤ (125 : ℝ) / 128 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
    have heq : Real.log (125 / 128 : ℝ) = 3 * Real.log 5 - 7 * Real.log 2 := by
      have h1 : Real.log (125 / 128 : ℝ) = Real.log (5 ^ 3 / 2 ^ 7 : ℝ) := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    linarith
  have h5lo_ineq : 7 * Real.log 2 - 3 * Real.log 5 ≤ (128 : ℝ) / 125 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128 / 125)
    have heq : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
      have h1 : Real.log (128 / 125 : ℝ) = Real.log (2 ^ 7 / 5 ^ 3 : ℝ) := by norm_num
      rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

lemma c5_binEntropy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binEntropy p := by
  have heq := c3_binEntropy_eq_on_Ioo hp0 hp1
  have h1 : Real.log p < 0 := Real.log_neg hp0 hp1
  have h2 : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  have h3 : 0 < p * (-Real.log p) := mul_pos hp0 (by linarith)
  have h4 : 0 < (1 - p) * (-Real.log (1 - p)) := mul_pos (by linarith) (by linarith)
  linarith

lemma c5_binEntropy_lt_log_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ 1 / 2) :
    binEntropy p < Real.log 2 := by
  have heq := c3_binEntropy_eq_on_Ioo hp0 hp1
  have hhalf0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 : ℝ) / 2 < 1 := by norm_num
  have h1 : (1 - p) ≠ 1 / 2 := by
    intro hcontra
    apply hne
    linarith
  have g1 := c2_gibbs_strict_ineq hp0 hhalf0 hne
  have g2 := c2_gibbs_strict_ineq (by linarith) hhalf0 h1
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have e1 : p * Real.log (p / (1 / 2)) = p * Real.log p + p * Real.log 2 := by
    rw [Real.log_div (ne_of_gt hp0) (by norm_num), hlog2]
    ring
  have e2 : (1 - p) * Real.log ((1 - p) / (1 / 2))
      = (1 - p) * Real.log (1 - p) + (1 - p) * Real.log 2 := by
    rw [Real.log_div (ne_of_gt (by linarith : (0:ℝ) < 1 - p)) (by norm_num), hlog2]
    ring
  have h3 : p * Real.log p + p * Real.log 2 > p - 1 / 2 := by linarith
  have h4 : (1 - p) * Real.log (1 - p) + (1 - p) * Real.log 2 > (1 - p) - 1 / 2 := by linarith
  have h5 : p * Real.log 2 + (1 - p) * Real.log 2 = Real.log 2 := by ring
  have key : p * Real.log p + (1 - p) * Real.log (1 - p) > -Real.log 2 := by linarith
  rw [heq]
  linarith

lemma c5_capacity_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun x => Real.log 2 - binEntropy (x / 2))
      (-(Real.log ((1 - p / 2) / (p / 2)) / 2)) p ∧
    -(Real.log ((1 - p / 2) / (p / 2)) / 2) < 0 := by
  have hhalf0 : 0 < p / 2 := by linarith
  have hhalf1 : p / 2 < 1 := by linarith
  have hbin : HasDerivAt binEntropy (Real.log ((1 - p / 2) / (p / 2))) (p / 2) :=
    c2_binEntropy_hasDerivAt hhalf0 hhalf1
  have hcomp : HasDerivAt (fun x : ℝ => binEntropy (x / 2))
      (Real.log ((1 - p / 2) / (p / 2)) / 2) p := by
    have h := hbin.comp p ((hasDerivAt_id (p : ℝ)).div_const 2)
    convert h using 1
    · funext x
      simp
    · ring
  have hsub : HasDerivAt (fun x : ℝ => Real.log 2 - binEntropy (x / 2))
      (-(Real.log ((1 - p / 2) / (p / 2)) / 2)) p :=
    hcomp.const_sub (Real.log 2)
  have hratio : 1 < (1 - p / 2) / (p / 2) := by
    rw [one_lt_div (by linarith)]
    nlinarith
  have hlogpos : 0 < Real.log ((1 - p / 2) / (p / 2)) :=
    Real.log_pos hratio
  have hneg : -(Real.log ((1 - p / 2) / (p / 2)) / 2) < 0 := by linarith
  exact ⟨hsub, hneg⟩

lemma c5_capacity_strictAntiOn :
    StrictAntiOn (fun p => Real.log 2 - binEntropy (p / 2)) (Set.Ioo (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun p => Real.log 2 - binEntropy (p / 2)) (Set.Ioo (0 : ℝ) 1) := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hp1 : p < 1 := hp.2
    have hd := (c5_capacity_hasDerivAt hp0 hp1).1
    exact hd.continuousAt.continuousWithinAt
  have hderiv : ∀ p ∈ interior (Set.Ioo (0 : ℝ) 1),
      deriv (fun x => Real.log 2 - binEntropy (x / 2)) p < 0 := by
    intro p hp
    have hmem : p ∈ Set.Ioo (0 : ℝ) 1 := by
      have hsub : interior (Set.Ioo (0 : ℝ) 1) ⊆ Set.Ioo (0 : ℝ) 1 := interior_subset
      exact hsub hp
    have hp0 : 0 < p := hmem.1
    have hp1 : p < 1 := hmem.2
    have hd := (c5_capacity_hasDerivAt hp0 hp1).1
    rw [hd.deriv]
    exact (c5_capacity_hasDerivAt hp0 hp1).2
  exact strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) 1) hcont hderiv

theorem c5_target_12_exact :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      0 < Real.log 2 - binEntropy (p / 2) ∧
      Real.log 2 - binEntropy (p / 2) < Real.log 2) ∧
    StrictAntiOn (fun p => Real.log 2 - binEntropy (p / 2)) (Set.Ioo (0 : ℝ) 1) ∧
    ((1098 / 1000 : ℝ) < Real.log 3 ∧ Real.log 3 < 1099 / 1000 ∧
     (1609 / 1000 : ℝ) < Real.log 5 ∧ Real.log 5 < 1610 / 1000) ∧
    (0 < Real.log 2 - binEntropy ((1 / 2 : ℝ) / 2) ∧
     Real.log 2 - binEntropy ((1 / 2 : ℝ) / 2) < Real.log 2 ∧
     0 < Real.log 2 - binEntropy ((1 / 5 : ℝ) / 2) ∧
     Real.log 2 - binEntropy ((1 / 5 : ℝ) / 2) < Real.log 2 ∧
     0 < Real.log 2 - binEntropy ((4 / 5 : ℝ) / 2) ∧
     Real.log 2 - binEntropy ((4 / 5 : ℝ) / 2) < Real.log 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp0 : 0 < p := hp.1
    have hp1 : p < 1 := hp.2
    have hhalf0 : 0 < p / 2 := by linarith
    have hhalf1 : p / 2 < 1 := by linarith
    have hne : p / 2 ≠ 1 / 2 := by
      intro hcontra
      linarith
    have hpos : 0 < binEntropy (p / 2) := c5_binEntropy_pos hhalf0 hhalf1
    have hlt : binEntropy (p / 2) < Real.log 2 :=
      c5_binEntropy_lt_log_two hhalf0 hhalf1 hne
    exact ⟨by linarith, by linarith⟩
  · exact c5_capacity_strictAntiOn
  · exact c5_log_three_five_bounds
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hhalf : 0 < (1 / 2 : ℝ) / 2 := by norm_num
      have hhalf1 : (1 / 2 : ℝ) / 2 < 1 := by norm_num
      have hne : (1 / 2 : ℝ) / 2 ≠ 1 / 2 := by norm_num
      have hpos : 0 < binEntropy ((1 / 2 : ℝ) / 2) := c5_binEntropy_pos hhalf hhalf1
      have hlt : binEntropy ((1 / 2 : ℝ) / 2) < Real.log 2 :=
        c5_binEntropy_lt_log_two hhalf hhalf1 hne
      linarith
    · have hhalf : 0 < (1 / 2 : ℝ) / 2 := by norm_num
      have hhalf1 : (1 / 2 : ℝ) / 2 < 1 := by norm_num
      have hne : (1 / 2 : ℝ) / 2 ≠ 1 / 2 := by norm_num
      have hpos : 0 < binEntropy ((1 / 2 : ℝ) / 2) := c5_binEntropy_pos hhalf hhalf1
      have hlt : binEntropy ((1 / 2 : ℝ) / 2) < Real.log 2 :=
        c5_binEntropy_lt_log_two hhalf hhalf1 hne
      linarith
    · have hhalf : 0 < (1 / 5 : ℝ) / 2 := by norm_num
      have hhalf1 : (1 / 5 : ℝ) / 2 < 1 := by norm_num
      have hne : (1 / 5 : ℝ) / 2 ≠ 1 / 2 := by norm_num
      have hpos : 0 < binEntropy ((1 / 5 : ℝ) / 2) := c5_binEntropy_pos hhalf hhalf1
      have hlt : binEntropy ((1 / 5 : ℝ) / 2) < Real.log 2 :=
        c5_binEntropy_lt_log_two hhalf hhalf1 hne
      linarith
    · have hhalf : 0 < (1 / 5 : ℝ) / 2 := by norm_num
      have hhalf1 : (1 / 5 : ℝ) / 2 < 1 := by norm_num
      have hne : (1 / 5 : ℝ) / 2 ≠ 1 / 2 := by norm_num
      have hpos : 0 < binEntropy ((1 / 5 : ℝ) / 2) := c5_binEntropy_pos hhalf hhalf1
      have hlt : binEntropy ((1 / 5 : ℝ) / 2) < Real.log 2 :=
        c5_binEntropy_lt_log_two hhalf hhalf1 hne
      linarith
    · have hhalf : 0 < (4 / 5 : ℝ) / 2 := by norm_num
      have hhalf1 : (4 / 5 : ℝ) / 2 < 1 := by norm_num
      have hne : (4 / 5 : ℝ) / 2 ≠ 1 / 2 := by norm_num
      have hpos : 0 < binEntropy ((4 / 5 : ℝ) / 2) := c5_binEntropy_pos hhalf hhalf1
      have hlt : binEntropy ((4 / 5 : ℝ) / 2) < Real.log 2 :=
        c5_binEntropy_lt_log_two hhalf hhalf1 hne
      linarith
    · have hhalf : 0 < (4 / 5 : ℝ) / 2 := by norm_num
      have hhalf1 : (4 / 5 : ℝ) / 2 < 1 := by norm_num
      have hne : (4 / 5 : ℝ) / 2 ≠ 1 / 2 := by norm_num
      have hpos : 0 < binEntropy ((4 / 5 : ℝ) / 2) := c5_binEntropy_pos hhalf hhalf1
      have hlt : binEntropy ((4 / 5 : ℝ) / 2) < Real.log 2 :=
        c5_binEntropy_lt_log_two hhalf hhalf1 hne
      linarith

def c6_starTN : TensorNetwork (Fin 5) (Fin 4) (fun _ => 2) where
  src := Fin.castSucc
  dst := fun _ => (4 : Fin 5)
  bondDim := fun _ => 2
  bondDim_pos := fun _ => by decide
  bdry := Fin.castSucc
  vertex := fun _ _ _ => 0
  vertex_local := fun _ _ _ _ _ _ _ => rfl

lemma c7_star_noisy_qec_threshold {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    binEntropy p < 2 * Real.log 2 := by
  have hle : binEntropy p ≤ Real.log 2 := c4_binEntropy_le_log_two hp.1 hp.2
  have hpos : 0 < Real.log 2 := c4_log_two_pos
  have hlt : Real.log 2 < 2 * Real.log 2 := by linarith
  exact lt_of_le_of_lt hle hlt

lemma c12_star_homologous_mem :
    ({0, 1} : Finset (Fin 5)) ∈ homologousCuts c6_starTN ({0, 1} : Finset (Fin 4)) := by
  have hcond : ∀ i : Fin 4, i.castSucc ∈ ({0, 1} : Finset (Fin 5)) ↔ i ∈ ({0, 1} : Finset (Fin 4)) := by
    intro i
    constructor
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      fin_cases i <;> simp_all
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      fin_cases i <;> simp_all
  simp only [homologousCuts, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hcond⟩

lemma c12_star_homologous_cond {Γ : Finset (Fin 5)}
    (hΓ : Γ ∈ homologousCuts c6_starTN ({0, 1} : Finset (Fin 4))) :
    ∀ i : Fin 4, i.castSucc ∈ Γ ↔ i ∈ ({0, 1} : Finset (Fin 4)) := by
  have h := hΓ
  simp only [homologousCuts, Finset.mem_filter] at h
  exact h.2

lemma c17_first_law_gap_deriv (S K : ℝ → ℝ) (S' K' : ℝ)
    (hS : HasDerivAt S S' 0) (hK : HasDerivAt K K' 0) :
    HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) (K' - S') 0 := by
  have h1 : HasDerivAt (fun s => K s - K 0) K' 0 := hK.sub_const (K 0)
  have h2 : HasDerivAt (fun s => S s - S 0) S' 0 := hS.sub_const (S 0)
  exact h1.sub h2

lemma c17_law2_law3_blind (S K : ℝ → ℝ) (S' K' : ℝ)
    (hS : HasDerivAt S S' 0) (hK : HasDerivAt K K' 0)
    (hle : ∀ s, S s - S 0 ≤ K s - K 0) :
    S' = K' ∧ HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) 0 0 :=
  c4_target_10_exact.1 K S K' S' hK hS hle

lemma c17_log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

-- 1.  Star-code cut area.  `rtMinCutArea` is an `sInf` over the image of
-- the homologous-cut family under `A ↦ log (rtCutBond N A) / log 2`.
-- The homologous cut `{0,1}` (bond `4`) attains the infimum, and every
-- other homologous cut has bond `≥ 4` because the two boundary legs
-- `2, 3` (resp. `0, 1`) always contribute two cut edges of dimension `2`.

lemma c18_t10_K0_eq_S0 :
    -((1 / 3 + (0 : ℝ)) * Real.log (1 / 3) + (2 / 3 - 0) * Real.log (2 / 3)) =
      binEntropy (1 / 3 + (0 : ℝ)) := by
  simp only [binEntropy]
  norm_num

lemma c18_star_bdry_inj : Function.Injective c6_starTN.bdry := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [c6_starTN]

lemma c18_t12_log81 :
    4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 ≤ 1 / 80 := by
  have h1 : Real.log (81 / 80 : ℝ) ≤ 81 / 80 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (81 / 80 : ℝ) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    have : (81 / 80 : ℝ) = 3 ^ 4 / (2 ^ 4 * 5) := by norm_num
    rw [this]
    rw [Real.log_div (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow]
    norm_num
    ring
  rw [h2] at h1
  linarith

lemma c18_final_log_two_pos : 0 < Real.log 2 :=
  c17_log_two_pos

-- ============================================================
-- Final targets: exact verbatim Challenge.lean signatures,
-- each a 1-line delegation to the matching verified brick.
-- ============================================================

lemma qth_thm_2_1_scalar :
    (∀ (S K : ℝ → ℝ) (S' K' : ℝ),
      HasDerivAt S S' 0 → HasDerivAt K K' 0 →
      (∀ᶠ s in nhds 0, S s - S 0 ≤ K s - K 0) →
      S' = K' ∧ HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) 0 0) ∧
    (let S : ℝ → ℝ := fun s => binEntropy (1 / 3 + s)
     let K : ℝ → ℝ := fun s => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3))
     let D : ℝ → ℝ := fun s => (K s - K 0) - (S s - S 0)
     let D' : ℝ → ℝ := fun s => Real.log ((1 / 3 + s) / (1 / 3)) - Real.log ((2 / 3 - s) / (2 / 3))
     HasDerivAt S (Real.log 2) 0 ∧
     HasDerivAt K (Real.log 2) 0 ∧
     HasDerivAt D 0 0 ∧
     0 < Real.log 2 ∧
     (∀ s, -(1 / 3 : ℝ) < s → s < 2 / 3 → HasDerivAt D (D' s) s) ∧
     HasDerivAt D' (9 / 2) 0 ∧
     (∀ s, -(1 / 3 : ℝ) < s → s < 2 / 3 → s ≠ 0 → 0 < D s)) := by
  refine ⟨?_, ?_⟩
  · intro S K S' K' hS hK hle
    have hg0 : (fun s => (K s - K 0) - (S s - S 0)) 0 = 0 := by simp
    have hg_min : IsLocalMin (fun s => (K s - K 0) - (S s - S 0)) 0 := by
      filter_upwards [hle] with x hx
      simp only [hg0]
      linarith
    have hg_deriv : HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) (K' - S') 0 := by
      have h1 : HasDerivAt (fun s => K s - K 0) K' 0 := by
        convert hK.sub (hasDerivAt_const (0 : ℝ) (K 0)) using 1; ring
      have h2 : HasDerivAt (fun s => S s - S 0) S' 0 := by
        convert hS.sub (hasDerivAt_const (0 : ℝ) (S 0)) using 1; ring
      exact h1.sub h2
    have hzero : K' - S' = 0 := hg_min.hasDerivAt_eq_zero hg_deriv
    refine ⟨by linarith, ?_⟩
    rw [hzero] at hg_deriv
    exact hg_deriv
  · intro S K D D'
    have hA : HasDerivAt (fun s : ℝ => 1 / 3 + s) 1 0 := by
      exact (hasDerivAt_id (0 : ℝ)).const_add (1 / 3 : ℝ)
    have hB : HasDerivAt (fun s : ℝ => 2 / 3 - s) (-1) 0 := by
      exact (hasDerivAt_id (0 : ℝ)).const_sub (2 / 3 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ => (1 / 3 + s) * Real.log (1 / 3 + s)) (Real.log (1 / 3) + 1) 0 := by
      have h := hA.mul (hA.log (by norm_num))
      convert h using 1
      norm_num
    have h2 : HasDerivAt (fun s : ℝ => (2 / 3 - s) * Real.log (2 / 3 - s)) (-(Real.log (2 / 3) + 1)) 0 := by
      have h := hB.mul (hB.log (by norm_num))
      convert h using 1
      norm_num
      ring
    have h13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    have h23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num)]
    have hS : HasDerivAt S (Real.log 2) 0 := by
      have h3 : HasDerivAt
          (fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3 + s) + (2 / 3 - s) * Real.log (2 / 3 - s)))
          (Real.log 2) 0 := by
        have h := (h1.add h2).neg
        convert h using 1
        rw [h13, h23]
        ring
      have hfun : S = (fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3 + s) + (2 / 3 - s) * Real.log (2 / 3 - s))) := by
        funext s
        simp only [S, binEntropy]
        have hsub : (1 : ℝ) - (1 / 3 + s) = 2 / 3 - s := by ring
        rw [hsub]
      rw [hfun]
      exact h3
    have hK : HasDerivAt K (Real.log 2) 0 := by
      have h3 : HasDerivAt
          (fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)))
          (Real.log 2) 0 := by
        have h := ((hA.const_mul (Real.log (1 / 3))).add (hB.const_mul (Real.log (2 / 3)))).neg
        have hderiv : -(Real.log (1 / 3) * 1 + Real.log (2 / 3) * -1) = Real.log 2 := by
          rw [h13, h23]
          ring
        rw [hderiv] at h
        have hfun : (fun s : ℝ => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)))
            = -((fun y => Real.log (1 / 3) * (1 / 3 + y)) + fun y => Real.log (2 / 3) * (2 / 3 - y)) := by
          funext s
          show -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)) =
            -((Real.log (1 / 3) * (1 / 3 + s)) + Real.log (2 / 3) * (2 / 3 - s))
          ring
        rw [hfun]
        exact h
      exact h3
    have hD : HasDerivAt D 0 0 := by
      have hgap := c17_first_law_gap_deriv S K (Real.log 2) (Real.log 2) hS hK
      have hderiv : Real.log 2 - Real.log 2 = (0 : ℝ) := by ring
      rw [hderiv] at hgap
      exact hgap
    have hD_all : ∀ s, -(1 / 3 : ℝ) < s → s < 2 / 3 → HasDerivAt D (D' s) s := by
      intro s hs1 hs2
      have ha : (0 : ℝ) < 1 / 3 + s := by linarith
      have hb : (0 : ℝ) < 2 / 3 - s := by linarith
      have hAs : HasDerivAt (fun t : ℝ => 1 / 3 + t) 1 s := (hasDerivAt_id s).const_add (1 / 3 : ℝ)
      have hBs : HasDerivAt (fun t : ℝ => 2 / 3 - t) (-1) s := (hasDerivAt_id s).const_sub (2 / 3 : ℝ)
      have h1s : HasDerivAt (fun t : ℝ => (1 / 3 + t) * Real.log (1 / 3 + t))
          (Real.log (1 / 3 + s) + 1) s := by
        have h := hAs.mul (hAs.log (ne_of_gt ha))
        convert h using 1
        rw [one_mul, mul_one_div_cancel (ne_of_gt ha)]
      have h2s : HasDerivAt (fun t : ℝ => (2 / 3 - t) * Real.log (2 / 3 - t))
          (-(Real.log (2 / 3 - s) + 1)) s := by
        have h := hBs.mul (hBs.log (ne_of_gt hb))
        convert h using 1
        rw [neg_one_mul, mul_div_cancel₀ (-1 : ℝ) (ne_of_gt hb)]
        ring
      have hSs : HasDerivAt S (Real.log (2 / 3 - s) - Real.log (1 / 3 + s)) s := by
        have h3 := (h1s.add h2s).neg
        have hfun : S = (fun t : ℝ => -((1 / 3 + t) * Real.log (1 / 3 + t) +
            (2 / 3 - t) * Real.log (2 / 3 - t))) := by
          funext t
          simp only [S, binEntropy]
          have hsub : (1 : ℝ) - (1 / 3 + t) = 2 / 3 - t := by ring
          rw [hsub]
        rw [hfun]
        convert h3 using 1
        ring
      have hKs : HasDerivAt K (Real.log (2 / 3) - Real.log (1 / 3)) s := by
        have h3 := ((hAs.mul_const (Real.log (1 / 3))).add (hBs.mul_const (Real.log (2 / 3)))).neg
        convert h3 using 1
        ring
      have hDs := (hKs.sub (hasDerivAt_const s (K 0))).sub (hSs.sub (hasDerivAt_const s (S 0)))
      have hval : (Real.log (2 / 3) - Real.log (1 / 3) - 0) -
          (Real.log (2 / 3 - s) - Real.log (1 / 3 + s) - 0) = D' s := by
        dsimp only [D']
        rw [Real.log_div (ne_of_gt ha) (by norm_num), Real.log_div (ne_of_gt hb) (by norm_num)]
        ring
      rw [hval] at hDs
      exact hDs
    have h2nd : HasDerivAt D' (9 / 2) 0 := by
      have hA' : HasDerivAt (fun s : ℝ => (1 / 3 + s) / (1 / 3)) 3 0 := by
        have h := hA.div_const (1 / 3 : ℝ)
        convert h using 1
        field_simp
      have hB' : HasDerivAt (fun s : ℝ => (2 / 3 - s) / (2 / 3)) (-3 / 2) 0 := by
        have h := hB.div_const (2 / 3 : ℝ)
        convert h using 1
        field_simp
      have h1' := hA'.log (by norm_num)
      have h2' := hB'.log (by norm_num)
      have h := h1'.sub h2'
      convert h using 1
      field_simp
      ring
    have hpos : ∀ s, -(1 / 3 : ℝ) < s → s < 2 / 3 → s ≠ 0 → 0 < D s := by
      intro s hs1 hs2 hne
      have hKS0 : K 0 = S 0 := c18_t10_K0_eq_S0
      have hD_eq : D s = K s - S s := by
        simp only [D]
        rw [hKS0]
        ring
      rw [hD_eq]
      have ha : (0 : ℝ) < 1 / 3 + s := by linarith
      have hb : (0 : ℝ) < 2 / 3 - s := by linarith
      have hne1 : (1 / 3 : ℝ) / (1 / 3 + s) ≠ 1 := by
        intro hc
        have hc' : s = 0 := by
          rw [div_eq_one_iff_eq (by linarith)] at hc
          linarith
        exact hne hc'
      have hne2 : (2 / 3 : ℝ) / (2 / 3 - s) ≠ 1 := by
        intro hc
        have hc' : s = 0 := by
          rw [div_eq_one_iff_eq (by linarith)] at hc
          linarith
        exact hne hc'
      have hS_eq : S s = -((1 / 3 + s) * Real.log (1 / 3 + s) + (2 / 3 - s) * Real.log (2 / 3 - s)) := by
        simp only [S, binEntropy]
        have hsub : (1 : ℝ) - (1 / 3 + s) = 2 / 3 - s := by ring
        rw [hsub]
      have hK_eq : K s = -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3)) := by
        simp only [K]
      rw [hS_eq, hK_eq]
      have h3 : (1 / 3 + s) * Real.log (1 / 3 + s) - (1 / 3 + s) * Real.log (1 / 3)
          > (1 / 3 + s) - 1 / 3 := by
        have hkey : Real.log (1 / 3 + s) - Real.log (1 / 3) > 1 - (1 / 3) / (1 / 3 + s) := by
          have hlog : Real.log ((1 / 3 : ℝ) / (1 / 3 + s)) = Real.log (1 / 3) - Real.log (1 / 3 + s) := by
            rw [Real.log_div (by norm_num) (ne_of_gt ha)]
          have h1' : Real.log ((1 / 3 : ℝ) / (1 / 3 + s)) < (1 / 3 : ℝ) / (1 / 3 + s) - 1 := by
            have := Real.log_lt_sub_one_of_pos (by positivity) hne1
            simpa using this
          rw [hlog] at h1'
          linarith
        have hmul := mul_lt_mul_of_pos_left hkey ha
        have h1 : (1 / 3 + s) * (Real.log (1 / 3 + s) - Real.log (1 / 3))
            = (1 / 3 + s) * Real.log (1 / 3 + s) - (1 / 3 + s) * Real.log (1 / 3) := by ring
        have h2 : (1 / 3 + s) * (1 - (1 / 3) / (1 / 3 + s)) = (1 / 3 + s) - 1 / 3 := by
          have hne0 : (1 / 3 : ℝ) + s ≠ 0 := by linarith
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hne0]
        linarith
      have h4 : (2 / 3 - s) * Real.log (2 / 3 - s) - (2 / 3 - s) * Real.log (2 / 3)
          > (2 / 3 - s) - 2 / 3 := by
        have hkey : Real.log (2 / 3 - s) - Real.log (2 / 3) > 1 - (2 / 3) / (2 / 3 - s) := by
          have hlog : Real.log ((2 / 3 : ℝ) / (2 / 3 - s)) = Real.log (2 / 3) - Real.log (2 / 3 - s) := by
            rw [Real.log_div (by norm_num) (ne_of_gt hb)]
          have h2' : Real.log ((2 / 3 : ℝ) / (2 / 3 - s)) < (2 / 3 : ℝ) / (2 / 3 - s) - 1 := by
            have := Real.log_lt_sub_one_of_pos (by positivity) hne2
            simpa using this
          rw [hlog] at h2'
          linarith
        have hmul := mul_lt_mul_of_pos_left hkey hb
        have h1 : (2 / 3 - s) * (Real.log (2 / 3 - s) - Real.log (2 / 3))
            = (2 / 3 - s) * Real.log (2 / 3 - s) - (2 / 3 - s) * Real.log (2 / 3) := by ring
        have h2 : (2 / 3 - s) * (1 - (2 / 3) / (2 / 3 - s)) = (2 / 3 - s) - 2 / 3 := by
          have hne0 : (2 / 3 : ℝ) - s ≠ 0 := by linarith
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hne0]
        linarith
      nlinarith
    exact ⟨hS, hK, hD, c17_log_two_pos, hD_all, h2nd, hpos⟩

lemma c20_t11_alg :
    ∀ (G_N δA δS δK δD : ℝ), 0 < G_N → δD = δK - δS →
      ((δA / (4 * G_N) + δS = 0) ↔ (δA / (4 * G_N) = δD - δK)) ∧
      (δK = δS → δS ≠ 0 →
        δD = 0 ∧ (δA / (4 * G_N) + δS = 0 → δA ≠ 0)) := by
  intro G_N δA δS δK δD _hG hD
  constructor
  · constructor <;> intro h <;> linarith
  · intro _hKS hS0
    constructor
    · linarith
    · intro h hA
      rw [hA] at h
      simp only [zero_div, zero_add] at h
      exact hS0 h

lemma c20_t11_bond : rtCutBond c6_starTN ({0, 1} : Finset (Fin 5)) = 4 := by
  simp only [rtCutBond, tnCutEdges, c6_starTN]
  decide

lemma c20_t12_b14 : binEntropy (1 / 4 : ℝ) = 2 * Real.log 2 - (3 / 4) * Real.log 3 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e1 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, h4]
    ring
  have e2 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  simp only [binEntropy]
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, e1, e2]
  ring

lemma c20_t12_b110 :
    binEntropy (1 / 10 : ℝ) = Real.log 2 + Real.log 5 - (9 / 5) * Real.log 3 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have e1 : Real.log (1 / 10 : ℝ) = -(Real.log 2 + Real.log 5) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, h10]
    ring
  have e2 : Real.log (9 / 10 : ℝ) = 2 * Real.log 3 - (Real.log 2 + Real.log 5) := by
    rw [Real.log_div (by norm_num) (by norm_num), h9, h10]
  simp only [binEntropy]
  rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num, e1, e2]
  ring

lemma c20_t12_b25 :
    binEntropy (2 / 5 : ℝ) = Real.log 5 - (2 / 5) * Real.log 2 - (3 / 5) * Real.log 3 := by
  have e1 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have e2 : Real.log (3 / 5 : ℝ) = Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  simp only [binEntropy]
  rw [show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num, e1, e2]
  ring

lemma qth_thm_2_3_scalar :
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
       Real.log 2 - binEntropy (2 / 5) < 22 / 1000) := by
  have hL2a : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL2b : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hB : (1098 / 1000 : ℝ) < Real.log 3 ∧ Real.log 3 < 1099 / 1000 ∧
      (1609 / 1000 : ℝ) < Real.log 5 ∧ Real.log 5 < 1610 / 1000 := c5_log_three_five_bounds
  refine ⟨?_, ?_, ?_⟩
  · intro p hp0 hp1
    exact c5_target_12_exact.1 p ⟨hp0, hp1⟩
  · intro p₁ p₂ hp₁₀ hp₁₂ hp₂₁
    exact c5_target_12_exact.2.1 (Set.mem_Ioo.mpr ⟨hp₁₀, by linarith⟩)
      (Set.mem_Ioo.mpr ⟨by linarith, hp₂₁⟩) hp₁₂
  · have h1 : Real.log 2 - binEntropy (1 / 4 : ℝ) = (3 / 4) * Real.log 3 - Real.log 2 := by
      rw [c20_t12_b14]; ring
    have h2 : Real.log 2 - binEntropy (1 / 10 : ℝ) = (9 / 5) * Real.log 3 - Real.log 5 := by
      rw [c20_t12_b110]; ring
    have h3 : Real.log 2 - binEntropy (2 / 5 : ℝ) =
        (7 / 5) * Real.log 2 + (3 / 5) * Real.log 3 - Real.log 5 := by
      rw [c20_t12_b25]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [hL2a]
    · linarith [hL2b]
    · rw [h1]; linarith [hB.1, hB.2.1, hL2a, hL2b]
    · rw [h1]; linarith [hB.1, hB.2.1, hL2a, hL2b]
    · rw [h2]; linarith [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hL2a, hL2b, c18_t12_log81]
    · rw [h2]; linarith [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hL2a, hL2b, c18_t12_log81]
    · rw [h3]; linarith [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hL2a, hL2b, c18_t12_log81]
    · rw [h3]; linarith [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hL2a, hL2b, c18_t12_log81]

lemma c20_binEntropy_half : binEntropy (1 / 2 : ℝ) = Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h2 : (1 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
  have h3 : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  simp only [binEntropy, h3]
  have h5 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    simp
  rw [h5]
  ring

-- Helper: rtCutBond of star network equals 4

lemma c21_t11_area :
    rtMinCutArea c6_starTN ({0, 1} : Finset (Fin 4)) = 2 := by
  have hmem := c12_star_homologous_mem
  have hbond := c20_t11_bond
  have hlog2 := c17_log_two_pos
  have h2_val : Real.log 4 / Real.log 2 = 2 := by
    have h3 : Real.log 4 = Real.log ((2 : ℝ) ^ 2) := by norm_num
    rw [h3, Real.log_pow]
    push_cast
    exact mul_div_cancel_right₀ 2 hlog2.ne'
  have hcut_eq : ∀ S ∈ homologousCuts c6_starTN ({0, 1} : Finset (Fin 4)),
      Real.log (rtCutBond c6_starTN S : ℝ) / Real.log 2 = 2 := by
    intro S hS
    have hcond := c12_star_homologous_cond hS
    have h0 : (0 : Fin 5) ∈ S := by
      have := hcond (0 : Fin 4); simp at this; exact this
    have h1 : (1 : Fin 5) ∈ S := by
      have := hcond (1 : Fin 4); simp at this; exact this
    have h2n : (2 : Fin 5) ∉ S := by
      have := hcond (2 : Fin 4); simp at this; exact this
    have h3n : (3 : Fin 5) ∉ S := by
      have := hcond (3 : Fin 4); simp at this; exact this
    by_cases h4mem : (4 : Fin 5) ∈ S
    · have hS' : S = ({0, 1, 4} : Finset (Fin 5)) := by
        ext x; fin_cases x <;> simp [h0, h1, h2n, h3n, h4mem]
      have hb : rtCutBond c6_starTN ({0, 1, 4} : Finset (Fin 5)) = 4 := by
        simp [rtCutBond, c6_starTN, tnCutEdges] <;> norm_num <;> rfl
      rw [hS', hb]
      simp only [Nat.cast_ofNat]
      exact h2_val
    · have hS' : S = ({0, 1} : Finset (Fin 5)) := by
        ext x; fin_cases x <;> simp [h0, h1, h2n, h3n, h4mem]
      rw [hS', hbond]
      simp only [Nat.cast_ofNat]
      exact h2_val
  have hle : rtMinCutArea c6_starTN ({0, 1} : Finset (Fin 4)) ≤ 2 := by
    have hmin : rtMinCutArea c6_starTN ({0, 1} : Finset (Fin 4))
        ≤ Real.log (rtCutBond c6_starTN ({0, 1} : Finset (Fin 5)) : ℝ) / Real.log 2 := by
      rw [rtMinCutArea]
      refine csInf_le ?_ ⟨{0, 1}, hmem, rfl⟩
      refine ⟨2, ?_⟩
      rintro _ ⟨S, hS, rfl⟩
      exact le_of_eq (hcut_eq S hS).symm
    rw [hcut_eq {0, 1} hmem] at hmin
    exact hmin
  have hge : 2 ≤ rtMinCutArea c6_starTN ({0, 1} : Finset (Fin 4)) := by
    rw [rtMinCutArea]
    refine le_csInf ⟨_, ⟨{0, 1}, hmem, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    exact le_of_eq (hcut_eq S hS).symm
  exact le_antisymm hle hge

lemma c23_t11_scalar (k : ℕ) (p : ℝ) :
    0 < (2 : ℝ) - (k : ℝ) * (binEntropy p / Real.log 2) ↔
      (k : ℝ) * binEntropy p < 2 * Real.log 2 := by
  have hlog : 0 < Real.log 2 := c18_final_log_two_pos
  constructor
  · intro h
    have h₁ : (k : ℝ) * (binEntropy p / Real.log 2) < 2 := by linarith
    have h₂ : (k : ℝ) * binEntropy p =
        (k : ℝ) * (binEntropy p / Real.log 2) * Real.log 2 := by
      field_simp
    have h₃ : (k : ℝ) * (binEntropy p / Real.log 2) * Real.log 2 <
        2 * Real.log 2 := mul_lt_mul_of_pos_right h₁ hlog
    linarith
  · intro h
    have h₁ : (k : ℝ) * (binEntropy p / Real.log 2) < 2 := by
      have h₂ : (k : ℝ) * (binEntropy p / Real.log 2) =
          (k : ℝ) * binEntropy p / Real.log 2 := by ring
      rw [h₂, div_lt_iff₀ hlog]
      linarith
    linarith

lemma qth_thm_2_2 :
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
  have harea : rtMinCutArea c6_starTN ({0, 1} : Finset (Fin 4)) = 2 := c21_t11_area
  have hhalf : binEntropy (1 / 2 : ℝ) = Real.log 2 := c20_binEntropy_half
  have hlog : 0 < Real.log 2 := c18_final_log_two_pos
  refine ⟨c20_t11_alg, c6_starTN, c18_star_bdry_inj, harea, ?_, ?_, ?_⟩
  · intro k p
    rw [harea]
    exact c23_t11_scalar k p
  · intro p hp0 hp1
    have hqec : binEntropy p < 2 * Real.log 2 := c7_star_noisy_qec_threshold ⟨hp0, hp1⟩
    have hqec' : ((1 : ℕ) : ℝ) * binEntropy p < 2 * Real.log 2 := by
      have hcast : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
      rw [hcast]
      have hmul : (1 : ℝ) * binEntropy p = binEntropy p := by ring
      rw [hmul]
      exact hqec
    have h := (c23_t11_scalar 1 p).mpr hqec'
    rw [harea]
    simpa using h
  · rw [harea, hhalf]
    have hdiv : Real.log 2 / Real.log 2 = 1 := div_self hlog.ne'
    rw [hdiv]
    norm_num

lemma c26_t9_unitary_star_mul_self (n : Type) [Fintype n] [DecidableEq n]
    (sigma : Matrix n n Complex) (g : sigma.IsHermitian) :
    star (g.eigenvectorUnitary : Matrix n n Complex) * (g.eigenvectorUnitary : Matrix n n Complex) = 1 := by
  have h := g.eigenvectorUnitary.prop
  simpa [Matrix.unitaryGroup] using h

lemma c28_t9_bridge (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∀ i j : n, ∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k
      = (star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)) j i := by
  intro i j
  simp [Matrix.mul_apply, Matrix.star_apply]

lemma c29_t9_delta (n : Type) [Fintype n] [DecidableEq n]
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) :
    ∀ i j : n, Complex.normSq ((star (hσ.eigenvectorUnitary : Matrix n n ℂ) *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) j i) = if j = i then 1 else 0 := by
  intro i j
  have hU := c26_t9_unitary_star_mul_self n σ hσ
  have hji : (star (hσ.eigenvectorUnitary : Matrix n n ℂ) *
        (hσ.eigenvectorUnitary : Matrix n n ℂ)) j i = (1 : Matrix n n ℂ) j i := by
    rw [hU]
  rw [hji, Matrix.one_apply]
  split
  · simp
  · simp

lemma c29_t9_overlap (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∀ i j : n, ∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k
      = (star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)) j i :=
  c28_t9_bridge n ρ σ hρ hσ

lemma c29_norm_sq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z)]

lemma c30_t9_conj_mul (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma c30_t9_mul_conj (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

lemma c30_t9_p (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∀ i j : n, ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2
      = Complex.normSq ((star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)) j i) := by
  intro i j
  rw [c29_t9_overlap n ρ σ hρ hσ i j, c29_norm_sq]

lemma c31_t9_right_inv (n : Type) [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (h : star A * A = 1) : A * star A = 1 := by
  have h1 : (star A).det * A.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have h2 : A.det * (star A).det = 1 := by
    rw [mul_comm]; exact h1
  have hA : IsUnit A.det :=
    ⟨Units.mk A.det (star A).det h2 h1, rfl⟩
  have h3 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have h4 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have h5 : star A = A⁻¹ := by
    calc star A = star A * 1 := (Matrix.mul_one _).symm
      _ = star A * (A * A⁻¹) := by rw [h3]
      _ = (star A * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * A⁻¹ := by rw [h]
      _ = A⁻¹ := Matrix.one_mul _
  rw [h5]
  exact h3

lemma c32_t9_W_unitary (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    let W : Matrix n n ℂ := star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)
    (star W * W = 1) ∧ (W * star W = 1) := by
  intro W
  have hU : star (hρ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    c26_t9_unitary_star_mul_self n ρ hρ
  have hV : star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hσ.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    c26_t9_unitary_star_mul_self n σ hσ
  have hUr : (hρ.eigenvectorUnitary : Matrix n n ℂ) * star (hρ.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    c31_t9_right_inv n (hρ.eigenvectorUnitary : Matrix n n ℂ) hU
  have hVr : (hσ.eigenvectorUnitary : Matrix n n ℂ) * star (hσ.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    c31_t9_right_inv n (hσ.eigenvectorUnitary : Matrix n n ℂ) hV
  have hkey : star W * W = 1 := by
    show star (star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)) *
      (star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)) = 1
    rw [star_mul, star_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc (hσ.eigenvectorUnitary : Matrix n n ℂ), hVr, Matrix.one_mul, hU]
  exact ⟨hkey, c31_t9_right_inv n W hkey⟩

lemma c32_t9_p_doubly (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    let W : Matrix n n ℂ := star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)
    (∀ i : n, ∑ j : n, Complex.normSq (W j i) = 1) ∧
      (∀ j : n, ∑ i : n, Complex.normSq (W j i) = 1) := by
  intro W
  have hWW := c32_t9_W_unitary n ρ σ hρ hσ
  have hcol : ∀ j : n, ∑ i : n, Complex.normSq (W j i) = 1 := by
    intro j
    have h1 : (W * star W) j j = 1 := by
      have h : W * star W = 1 := hWW.2
      rw [h]
      exact Matrix.one_apply_eq j
    have h2 : (W * star W) j j = ∑ i : n, (W j i * star (W j i) : ℂ) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.star_apply]
    have h3 : ∑ i : n, (W j i * star (W j i) : ℂ) = ∑ i : n, (Complex.normSq (W j i) : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [c30_t9_mul_conj]
    have h4 : (∑ i : n, (Complex.normSq (W j i) : ℂ)) = ((1 : ℝ) : ℂ) := by
      rw [← h3, ← h2]
      exact h1
    have h5 : (∑ i : n, Complex.normSq (W j i) : ℝ) = 1 := by
      have h6 : ((∑ i : n, Complex.normSq (W j i) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact h4
      exact_mod_cast h6
    exact h5
  have hrow : ∀ i : n, ∑ j : n, Complex.normSq (W j i) = 1 := by
    intro i
    have h1 : (star W * W) i i = 1 := by
      have h : star W * W = 1 := hWW.1
      rw [h]
      exact Matrix.one_apply_eq i
    have h2 : (star W * W) i i = ∑ j : n, (star (W j i) * W j i : ℂ) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.star_apply]
    have h3 : ∑ j : n, (star (W j i) * W j i : ℂ) = ∑ j : n, (Complex.normSq (W j i) : ℂ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [c30_t9_conj_mul]
    have h4 : (∑ j : n, (Complex.normSq (W j i) : ℂ)) = ((1 : ℝ) : ℂ) := by
      rw [← h3, ← h2]
      exact h1
    have h5 : (∑ j : n, Complex.normSq (W j i) : ℝ) = 1 := by
      have h6 : ((∑ j : n, Complex.normSq (W j i) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact h4
      exact_mod_cast h6
    exact h5
  exact ⟨hrow, hcol⟩

lemma c32_t9_p_def (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i j : n) :
    ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2
      = Complex.normSq ((star (hσ.eigenvectorUnitary : Matrix n n ℂ) * (hρ.eigenvectorUnitary : Matrix n n ℂ)) j i) :=
  c30_t9_p n ρ σ hρ hσ i j

lemma c33_t9_part1 (n : Type) [Fintype n] [DecidableEq n]
    (σ : Matrix n n ℂ) (hσ : σ.IsHermitian) :
    modEnergy σ σ hσ hσ = vnEntropy σ hσ := by
  have hp := c32_t9_p_def n σ σ hσ hσ
  have hdelta := c29_t9_delta n σ hσ
  simp only [modEnergy, vnEntropy]
  simp_rw [hp, hdelta]
  simp [Finset.sum_ite_eq']

lemma c43_t9_rowsum (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∀ i : n,
      ∑ j : n, ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 = 1 := by
  intro i
  have hp := c32_t9_p_doubly n ρ σ hρ hσ
  simp only [← c32_t9_p_def] at hp
  exact hp.1 i

lemma c43_t9_part2 (n : Type) [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    qRelEntropy ρ σ hρ hσ =
      (modEnergy ρ σ hρ hσ - modEnergy σ σ hσ hσ) - (vnEntropy ρ hρ - vnEntropy σ hσ) := by
  have hself : modEnergy σ σ hσ hσ = vnEntropy σ hσ := c33_t9_part1 n σ hσ
  have hrow := c43_t9_rowsum n ρ σ hρ hσ
  have hdecomp : qRelEntropy ρ σ hρ hσ = modEnergy ρ σ hρ hσ - vnEntropy ρ hρ := by
    simp only [qRelEntropy, modEnergy, vnEntropy]
    have h1 : ∀ i : n, ∑ j : n,
        hρ.eigenvalues i * ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) *
          (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 * Real.log (hρ.eigenvalues i)
        = hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := by
      intro i
      have h2 : ∑ j : n, hρ.eigenvalues i * ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) *
            (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 * Real.log (hρ.eigenvalues i)
          = ∑ j : n, (hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) *
            ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2, ← Finset.mul_sum, hrow i, mul_one]
    simp only [mul_sub, Finset.sum_sub_distrib, h1]
    ring
  linarith


theorem qth_thm_1_2 :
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
  refine ⟨fun n _ _ σ hσ => c33_t9_part1 n σ hσ,
          fun n _ _ ρ σ hρ hσ => c43_t9_part2 n ρ σ hρ hσ, ?_⟩
  intro n _ _ ρ σ hρ hσ hρ_dm hσ_dm hσ_pos
  have hsplit := c43_t9_part2 n ρ σ hρ hσ
  have hklein := c22_klein_inequality hρ hσ hρ_dm hσ_dm hσ_pos
  refine ⟨by linarith, ?_, fun hS => by linarith⟩
  constructor
  · intro heq
    exact hklein.2.mp (by linarith)
  · intro hρσ
    have hz := hklein.2.mpr hρσ
    linarith

/-! ### Part I (`Matrix`) → Part II (2×2 Qubit Density Matrices) Formal Spectral Bridge -/

lemma qth_diag_isHermitian {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ) :
    (Matrix.diagonal (fun k => (a k : ℂ))).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

lemma qth_diag_isDensityMatrix {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hsum : ∑ k, a k = 1) :
    IsDensityMatrix (Matrix.diagonal (fun k => (a k : ℂ))) := by
  refine ⟨qth_diag_isHermitian a, ?_, ?_⟩
  · intro v
    have hmul : dotProduct (star v) ((Matrix.diagonal (fun k => (a k : ℂ))).mulVec v) =
        ∑ k : n, ((a k * Complex.normSq (v k) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← mul_assoc, mul_comm (star (v k)), mul_assoc, c30_t9_conj_mul]
      push_cast; ring
    rw [hmul, ← Complex.ofReal_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (Complex.normSq_nonneg (v k)))
  · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum]
    simp

lemma qth_diag_eigenvector_eq {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ)
    (hM : (Matrix.diagonal (fun k => (a k : ℂ))).IsHermitian) (i k : n)
    (hne : (hM.eigenvectorBasis i).ofLp k ≠ 0) :
    hM.eigenvalues i = a k := by
  have h := congr_fun (hM.mulVec_eigenvectorBasis i) k
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, Complex.real_smul] at h
  have h' : ((a k : ℂ) - (hM.eigenvalues i : ℂ)) * (hM.eigenvectorBasis i).ofLp k = 0 := by
    linear_combination h
  have hsub : (a k : ℂ) - (hM.eigenvalues i : ℂ) = 0 :=
    (mul_eq_zero.mp h').resolve_right hne
  have heq : (hM.eigenvalues i : ℂ) = (a k : ℂ) := by linear_combination -hsub
  exact_mod_cast heq

lemma qth_basis_normSq_sums {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    (∀ i : n, ∑ k : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) = 1) ∧
    (∀ k : n, ∑ i : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) = 1) := by
  have hU := c26_t9_unitary_star_mul_self n M hM
  have hUr := c31_t9_right_inv n (hM.eigenvectorUnitary : Matrix n n ℂ) hU
  constructor
  · intro i
    have h1 : (star (hM.eigenvectorUnitary : Matrix n n ℂ) *
        (hM.eigenvectorUnitary : Matrix n n ℂ)) i i = 1 := by
      rw [hU]; exact Matrix.one_apply_eq i
    have h2 : (∑ k : n, (Complex.normSq ((hM.eigenvectorBasis i).ofLp k) : ℂ)) = 1 := by
      rw [← h1, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Matrix.star_apply]
      have hcoef : (hM.eigenvectorUnitary : Matrix n n ℂ) k i = (hM.eigenvectorBasis i).ofLp k := rfl
      rw [hcoef, c30_t9_conj_mul]
    have h3 : ((∑ k : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; simpa using h2
    exact_mod_cast h3
  · intro k
    have h1 : ((hM.eigenvectorUnitary : Matrix n n ℂ) *
        star (hM.eigenvectorUnitary : Matrix n n ℂ)) k k = 1 := by
      rw [hUr]; exact Matrix.one_apply_eq k
    have h2 : (∑ i : n, (Complex.normSq ((hM.eigenvectorBasis i).ofLp k) : ℂ)) = 1 := by
      rw [← h1, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Matrix.star_apply]
      have hcoef : (hM.eigenvectorUnitary : Matrix n n ℂ) k i = (hM.eigenvectorBasis i).ofLp k := rfl
      rw [hcoef, c30_t9_mul_conj]
    have h3 : ((∑ i : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; simpa using h2
    exact_mod_cast h3

lemma qth_diag_eigenvalues_pos {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ)
    (hM : (Matrix.diagonal (fun k => (a k : ℂ))).IsHermitian)
    (hpos : ∀ k, 0 < a k) : ∀ i, 0 < hM.eigenvalues i := by
  intro i
  have hsum := (qth_basis_normSq_sums _ hM).1 i
  have hex : ∃ k : n, (hM.eigenvectorBasis i).ofLp k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ k : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [hall k, Complex.normSq_zero]
    linarith
  rcases hex with ⟨k, hk⟩
  rw [qth_diag_eigenvector_eq a hM i k hk]
  exact hpos k

lemma qth_diag_sum_eigenvalues {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ)
    (hM : (Matrix.diagonal (fun k => (a k : ℂ))).IsHermitian) (f : ℝ → ℝ) :
    ∑ i : n, f (hM.eigenvalues i) = ∑ k : n, f (a k) := by
  have hsums := qth_basis_normSq_sums _ hM
  calc
    ∑ i : n, f (hM.eigenvalues i)
      = ∑ i : n, (∑ k : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k)) * f (hM.eigenvalues i) := by
        refine Finset.sum_congr rfl (fun i _ => by rw [hsums.1 i, one_mul])
    _ = ∑ i : n, ∑ k : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) * f (hM.eigenvalues i) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_mul _ _ _)
    _ = ∑ i : n, ∑ k : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) * f (a k) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
        by_cases hk : (hM.eigenvectorBasis i).ofLp k = 0
        · rw [hk, Complex.normSq_zero, zero_mul, zero_mul]
        · rw [qth_diag_eigenvector_eq a hM i k hk]
    _ = ∑ k : n, ∑ i : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k) * f (a k) :=
        Finset.sum_comm
    _ = ∑ k : n, (∑ i : n, Complex.normSq ((hM.eigenvectorBasis i).ofLp k)) * f (a k) := by
        refine Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm)
    _ = ∑ k : n, f (a k) := by
        refine Finset.sum_congr rfl (fun k _ => by rw [hsums.2 k, one_mul])

lemma qth_diag_vnEntropy {n : Type} [Fintype n] [DecidableEq n] (a : n → ℝ)
    (hM : (Matrix.diagonal (fun k => (a k : ℂ))).IsHermitian) :
    vnEntropy (Matrix.diagonal (fun k => (a k : ℂ))) hM = -∑ k : n, a k * Real.log (a k) := by
  simp only [vnEntropy]
  rw [qth_diag_sum_eigenvalues a hM (fun x => x * Real.log x)]

lemma qth_diag_modEnergy {n : Type} [Fintype n] [DecidableEq n] (a b : n → ℝ)
    (hρ : (Matrix.diagonal (fun k => (a k : ℂ))).IsHermitian)
    (hσ : (Matrix.diagonal (fun k => (b k : ℂ))).IsHermitian) :
    modEnergy (Matrix.diagonal (fun k => (a k : ℂ))) (Matrix.diagonal (fun k => (b k : ℂ))) hρ hσ =
      -∑ k : n, a k * Real.log (b k) := by
  have hquad : ∀ j : n,
      ∑ i : n, hρ.eigenvalues i *
        ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 =
      ∑ k : n, a k * Complex.normSq ((hσ.eigenvectorBasis j).ofLp k) := by
    intro j
    have hspec := c32_spectral_quad_complex hρ (hσ.eigenvectorBasis j)
    have hlhs : ∑ p : n, ∑ q : n,
        star ((hσ.eigenvectorBasis j).ofLp p) *
          (Matrix.diagonal (fun k => (a k : ℂ))) p q *
          (hσ.eigenvectorBasis j).ofLp q =
        ((∑ k : n, a k * Complex.normSq ((hσ.eigenvectorBasis j).ofLp k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [mul_comm (star ((hσ.eigenvectorBasis j).ofLp p)), mul_assoc, c30_t9_conj_mul]
      push_cast; ring
    have hrhs : ∑ i : n, ((hρ.eigenvalues i *
        ‖@inner ℂ (EuclideanSpace ℂ n) _ (hρ.eigenvectorBasis i) (hσ.eigenvectorBasis j)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i : n, hρ.eigenvalues i *
          ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hsymm : ‖@inner ℂ (EuclideanSpace ℂ n) _ (hρ.eigenvectorBasis i) (hσ.eigenvectorBasis j)‖ =
          ‖@inner ℂ (EuclideanSpace ℂ n) _ (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ :=
        norm_inner_symm _ _
      have hinner : @inner ℂ (EuclideanSpace ℂ n) _ (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) =
          ∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      rw [hsymm, hinner]
    have hceq : ((∑ i : n, hρ.eigenvalues i *
        ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k : n, a k * Complex.normSq ((hσ.eigenvectorBasis j).ofLp k) : ℝ) : ℂ) := by
      rw [← hrhs, ← hspec, hlhs]
    exact_mod_cast hceq
  have hsums := qth_basis_normSq_sums _ hσ
  simp only [modEnergy]
  congr 1
  calc
    ∑ i : n, ∑ j : n, hρ.eigenvalues i *
        ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 *
        Real.log (hσ.eigenvalues j)
      = ∑ j : n, ∑ i : n, hρ.eigenvalues i *
          ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 *
          Real.log (hσ.eigenvalues j) := Finset.sum_comm
    _ = ∑ j : n, (∑ i : n, hρ.eigenvalues i *
          ‖∑ k : n, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2) *
          Real.log (hσ.eigenvalues j) := by
        refine Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
    _ = ∑ j : n, (∑ k : n, a k * Complex.normSq ((hσ.eigenvectorBasis j).ofLp k)) *
          Real.log (hσ.eigenvalues j) := by
        refine Finset.sum_congr rfl (fun j _ => by rw [hquad j])
    _ = ∑ j : n, ∑ k : n, a k * (Complex.normSq ((hσ.eigenvectorBasis j).ofLp k) *
          Real.log (hσ.eigenvalues j)) := by
        refine Finset.sum_congr rfl (fun j _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => by ring))
    _ = ∑ k : n, ∑ j : n, a k * (Complex.normSq ((hσ.eigenvectorBasis j).ofLp k) *
          Real.log (hσ.eigenvalues j)) := Finset.sum_comm
    _ = ∑ k : n, a k * (∑ j : n, Complex.normSq ((hσ.eigenvectorBasis j).ofLp k) *
          Real.log (hσ.eigenvalues j)) := by
        refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
    _ = ∑ k : n, a k * (∑ j : n, Complex.normSq ((hσ.eigenvectorBasis j).ofLp k) *
          Real.log (b k)) := by
        refine Finset.sum_congr rfl (fun k _ => by
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hk : (hσ.eigenvectorBasis j).ofLp k = 0
          · rw [hk, Complex.normSq_zero, zero_mul, zero_mul]
          · rw [qth_diag_eigenvector_eq b hσ j k hk])
    _ = ∑ k : n, a k * Real.log (b k) := by
        refine Finset.sum_congr rfl (fun k _ => by
          rw [← Finset.sum_mul, hsums.2 k, one_mul])

lemma qth_diag_qRelEntropy {n : Type} [Fintype n] [DecidableEq n] (a b : n → ℝ)
    (hρ : (Matrix.diagonal (fun k => (a k : ℂ))).IsHermitian)
    (hσ : (Matrix.diagonal (fun k => (b k : ℂ))).IsHermitian) :
    qRelEntropy (Matrix.diagonal (fun k => (a k : ℂ))) (Matrix.diagonal (fun k => (b k : ℂ))) hρ hσ =
      (-∑ k : n, a k * Real.log (b k)) - (-∑ k : n, a k * Real.log (a k)) := by
  have hdecomp := qth_thm_1_2.2.1 n _ _ hρ hσ
  have hself := qth_thm_1_2.1 n _ hσ
  rw [hdecomp, hself, qth_diag_modEnergy a b hρ hσ, qth_diag_vnEntropy a hρ]
  ring

theorem qth_thm_2_1 :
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
  have hsc := qth_thm_2_1_scalar
  refine ⟨hsc.1, ?_⟩
  intro S K D D' σ ρ
  refine ⟨hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1,
    hsc.2.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2, ?_⟩
  let b : Fin 2 → ℝ := fun k => if k = 0 then (1 / 3 : ℝ) else (2 / 3 : ℝ)
  have hσ_eq : σ = Matrix.diagonal (fun k => (b k : ℂ)) := by
    ext i j; simp only [σ, b, Matrix.diagonal_apply]; split_ifs <;> rfl
  have hσ_herm : σ.IsHermitian := hσ_eq ▸ qth_diag_isHermitian b
  have hσ_dm : IsDensityMatrix σ := by
    rw [hσ_eq]
    refine qth_diag_isDensityMatrix b (fun k => ?_) ?_
    · fin_cases k <;> norm_num [b]
    · simp [Fin.sum_univ_two, b]; norm_num
  have hσ_pos : ∀ j, 0 < hσ_herm.eigenvalues j := by
    have h' : ∀ j, 0 < (qth_diag_isHermitian b).eigenvalues j :=
      qth_diag_eigenvalues_pos b (qth_diag_isHermitian b) (fun k => by fin_cases k <;> norm_num [b])
    simpa [hσ_eq] using h'
  refine ⟨hσ_herm, hσ_dm, hσ_pos, fun s hs1 hs2 => ?_⟩
  let a : Fin 2 → ℝ := fun k => if k = 0 then (1 / 3 + s : ℝ) else (2 / 3 - s : ℝ)
  have hρ_eq : ρ s = Matrix.diagonal (fun k => (a k : ℂ)) := by
    ext i j; simp only [ρ, a, Matrix.diagonal_apply]; split_ifs <;> rfl
  have hρ_herm : (ρ s).IsHermitian := hρ_eq ▸ qth_diag_isHermitian a
  have hρ_dm : IsDensityMatrix (ρ s) := by
    rw [hρ_eq]
    refine qth_diag_isDensityMatrix a (fun k => ?_) ?_
    · fin_cases k <;> simp [a] <;> linarith
    · simp [Fin.sum_univ_two, a]; ring
  refine ⟨hρ_herm, hρ_dm, ?_, ?_, ?_⟩
  · have hvn : vnEntropy (Matrix.diagonal (fun k => (a k : ℂ))) (qth_diag_isHermitian a) = S s := by
      rw [qth_diag_vnEntropy a]
      simp only [Fin.sum_univ_two, a, S, binEntropy]
      have hsub : (1 : ℝ) - (1 / 3 + s) = 2 / 3 - s := by ring
      norm_num [hsub]
    simpa [hρ_eq] using hvn
  · have hmod : modEnergy (Matrix.diagonal (fun k => (a k : ℂ)))
        (Matrix.diagonal (fun k => (b k : ℂ))) (qth_diag_isHermitian a) (qth_diag_isHermitian b) = K s := by
      rw [qth_diag_modEnergy a b]
      simp only [Fin.sum_univ_two, a, b, K]
      norm_num
    simpa [hρ_eq, hσ_eq] using hmod
  · have hrel : qRelEntropy (Matrix.diagonal (fun k => (a k : ℂ)))
        (Matrix.diagonal (fun k => (b k : ℂ))) (qth_diag_isHermitian a) (qth_diag_isHermitian b) = D s := by
      rw [qth_diag_qRelEntropy a b]
      have hKS0 : K 0 = S 0 := c18_t10_K0_eq_S0
      simp only [Fin.sum_univ_two, a, b, D, K, S, binEntropy] at hKS0 ⊢
      have hsub : (1 : ℝ) - (1 / 3 + s) = 2 / 3 - s := by ring
      have hsub0 : (1 : ℝ) - (1 / 3 + 0) = 2 / 3 - 0 := by ring
      norm_num [hsub, hsub0] at hKS0 ⊢
    simpa [hρ_eq, hσ_eq] using hrel

theorem qth_thm_2_3 :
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
  have hsc := qth_thm_2_3_scalar
  refine ⟨hsc.1, hsc.2.1, hsc.2.2, ?_⟩
  intro σ ρ_dep
  let b : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  have hσ_eq : σ = Matrix.diagonal (fun k => (b k : ℂ)) := rfl
  have hσ_herm : σ.IsHermitian := qth_diag_isHermitian b
  have hσ_dm : IsDensityMatrix σ :=
    qth_diag_isDensityMatrix b (fun _ => by norm_num [b]) (by simp [Fin.sum_univ_two, b])
  have hσ_pos : ∀ j, 0 < hσ_herm.eigenvalues j :=
    qth_diag_eigenvalues_pos b hσ_herm (fun _ => by norm_num [b])
  refine ⟨hσ_herm, hσ_dm, hσ_pos, fun p hp0 hp1 => ?_⟩
  let a : Fin 2 → ℝ := fun k => if k = 0 then (1 - p / 2 : ℝ) else (p / 2 : ℝ)
  have hρ_eq : ρ_dep p = Matrix.diagonal (fun k => (a k : ℂ)) := by
    ext i j; simp only [ρ_dep, a, Matrix.diagonal_apply]; split_ifs <;> rfl
  have hρ_herm : (ρ_dep p).IsHermitian := hρ_eq ▸ qth_diag_isHermitian a
  have hρ_dm : IsDensityMatrix (ρ_dep p) := by
    rw [hρ_eq]
    refine qth_diag_isDensityMatrix a (fun k => ?_) ?_
    · fin_cases k <;> simp [a] <;> linarith
    · simp [Fin.sum_univ_two, a]
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
  refine ⟨hρ_herm, hρ_dm, ?_, ?_, ?_⟩
  · have hvn : vnEntropy (Matrix.diagonal (fun k => (a k : ℂ))) (qth_diag_isHermitian a) =
        binEntropy (p / 2) := by
      rw [qth_diag_vnEntropy a]
      simp only [Fin.sum_univ_two, a, binEntropy]
      norm_num; ring
    simpa [hρ_eq] using hvn
  · have hmod : modEnergy (Matrix.diagonal (fun k => (a k : ℂ)))
        (Matrix.diagonal (fun k => (b k : ℂ))) (qth_diag_isHermitian a) (qth_diag_isHermitian b) =
        Real.log 2 := by
      rw [qth_diag_modEnergy a b]
      simp only [Fin.sum_univ_two, a, b]
      norm_num [hloghalf]; ring
    simpa [hρ_eq, hσ_eq] using hmod
  · have hrel : qRelEntropy (Matrix.diagonal (fun k => (a k : ℂ)))
        (Matrix.diagonal (fun k => (b k : ℂ))) (qth_diag_isHermitian a) (qth_diag_isHermitian b) =
        Real.log 2 - binEntropy (p / 2) := by
      rw [qth_diag_qRelEntropy a b]
      simp only [Fin.sum_univ_two, a, b, binEntropy]
      norm_num [hloghalf]; ring
    simpa [hρ_eq, hσ_eq] using hrel

end QTH
