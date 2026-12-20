import OMAReductions.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Reduction of the Matomaki-Radziwill Dirichlet polynomial mean-value bound
(Erdos67.erdos_67.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2).

We prove Gallagher's Mean Value Theorem for Dirichlet polynomials from first
principles using the triangular Fejer kernel K(t) = 1 - |t| / (2 * T) on
[-2 * T, 2 * T], Schur's test, logarithmic separation of integers, and
telescoping reciprocal-square tails. This unconditionally discharges the entire
unbounded regime T >= X * P1 ^ (1 / 12) / Q1 with explicit constant 88.

The remaining bounded regime T <= X * P1 ^ (1 / 12) / Q1 (where |t| <= T < X,
matching the range of the Halasz pretentiousness hypothesis) splits into:
- H1: the fixed-horizon central mean value on [-(X / Q1), X / Q1], removing the
  variable T and the prefactor (T / (X / Q1) + 1);
- H2: the bounded outer annulus X / Q1 <= |t| <= T <= X * P1 ^ (1 / 12) / Q1
  with pure linear prefactor T / (X / Q1).
-/

private lemma cpow_neg_one_add_I_mul {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) =
      ((n : ℝ)⁻¹ : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnc]
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast]
    exact (Complex.ofReal_log hnr.le).symm
  rw [hlog]
  have harg : (Real.log (n : ℝ) : ℂ) * -(1 + Complex.I * (t : ℂ)) =
      -(Real.log (n : ℝ) : ℂ) + -(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) := by ring
  rw [harg, Complex.exp_add]
  congr 1
  rw [show -(Real.log (n : ℝ) : ℂ) = ((-Real.log (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hnr]
  push_cast
  rfl

private lemma continuous_dirichlet_exp (I : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ =>
      ‖∑ n ∈ I, c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))‖ ^ 2) := by
  refine Continuous.pow (Continuous.norm ?_) 2
  refine continuous_finsetSum I (fun n _ => ?_)
  refine continuous_const.mul (Complex.continuous_exp.comp ?_)
  exact ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg

private lemma continuous_dirichlet_cpow {X : ℝ} (hX : 1 ≤ X) (S : Set ℕ) (f : ℕ → ℂ) :
    Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
        S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2) := by
  have heq :
      (fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
          S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2) =
      (fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
          (S.indicator f n * ((n : ℝ)⁻¹ : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))‖ ^ 2) := by
    ext t
    congr 2
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : X ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hceil (Finset.mem_Icc.mp hn).1)
    rw [cpow_neg_one_add_I_mul hn_pos t]
    ring
  rw [heq]
  exact continuous_dirichlet_exp _ _

private lemma fejer_sin_integral_zero (T ξ : ℝ) :
    ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.sin (ξ * t) = 0 := by
  have h1 :
      ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.sin (ξ * t) =
      ∫ t in (-2 * T)..(2 * T), (1 - |-t| / (2 * T)) * Real.sin (ξ * (-t)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t => (1 - |t| / (2 * T)) * Real.sin (ξ * t)) (a := -2 * T) (b := 2 * T)
    have ha : -(2 * T) = -2 * T := by ring
    have hb : -(-2 * T) = 2 * T := by ring
    rw [ha, hb] at hcomp
    exact hcomp.symm
  have h2 :
      ∫ t in (-2 * T)..(2 * T), (1 - |-t| / (2 * T)) * Real.sin (ξ * (-t)) =
      -(∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.sin (ξ * t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [abs_neg, mul_neg, Real.sin_neg]
    ring
  linarith

private lemma fejer_cos_integral_eq_two_mul {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t) =
      2 * ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (ξ * t) := by
  have hcont : Continuous (fun t : ℝ => (1 - |t| / (2 * T)) * Real.cos (ξ * t)) := by
    exact (continuous_const.sub (continuous_abs.div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := -2 * T) (b := (0 : ℝ)) (c := 2 * T)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [← hsplit]
  have hleft :
      ∫ t in (-2 * T)..(0 : ℝ), (1 - |t| / (2 * T)) * Real.cos (ξ * t) =
      ∫ t in (0 : ℝ)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t => (1 - |t| / (2 * T)) * Real.cos (ξ * t)) (a := (0 : ℝ)) (b := 2 * T)
    simp only [neg_zero] at hcomp
    rw [show -(2 * T) = -2 * T by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [abs_neg, mul_neg, Real.cos_neg]
  rw [hleft]
  have hright :
      ∫ t in (0 : ℝ)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t) =
      ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (ξ * t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [abs_of_nonneg ht.1]
  rw [hright]
  ring

private lemma fejer_cos_half_eval_zero {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (0 * t) = T := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * T),
      HasDerivAt (fun x => x - x ^ 2 / (4 * T)) ((1 - t / (2 * T)) * Real.cos (0 * t)) t := by
    intro t _
    have hd1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / (4 * T)) ((2 * t ^ (2 - 1)) / (4 * T)) t :=
      (hasDerivAt_pow 2 t).div_const (4 * T)
    have hsub := hd1.sub hd2
    refine hsub.congr_deriv ?_
    have hTne : T ≠ 0 := hT.ne'
    simp only [zero_mul, Real.cos_zero, mul_one, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hcont : Continuous (fun t : ℝ => (1 - t / (2 * T)) * Real.cos (0 * t)) := by
    exact (continuous_const.sub (continuous_id.div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  have hTne : T ≠ 0 := hT.ne'
  field_simp
  ring

private lemma fejer_cos_half_eval_ne_zero {T ξ : ℝ} (hT : 0 < T) (hξ : ξ ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (ξ * t) =
      (1 - Real.cos (2 * T * ξ)) / (2 * T * ξ ^ 2) := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * T),
      HasDerivAt
        (fun x => (1 - x / (2 * T)) * (Real.sin (ξ * x) / ξ) -
          Real.cos (ξ * x) / (2 * T * ξ ^ 2))
        ((1 - t / (2 * T)) * Real.cos (ξ * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => 1 - x / (2 * T)) (0 - 1 / (2 * T)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (2 * T))
    have hmul : HasDerivAt (fun x : ℝ => ξ * x) (ξ * 1) t :=
      (hasDerivAt_id t).const_mul ξ
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (ξ * x) / ξ)
        ((Real.cos (ξ * t) * (ξ * 1)) / ξ) t :=
      (Real.hasDerivAt_sin (ξ * t)).comp t hmul |>.div_const ξ
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (ξ * x) / (2 * T * ξ ^ 2))
        ((-Real.sin (ξ * t) * (ξ * 1)) / (2 * T * ξ ^ 2)) t :=
      (Real.hasDerivAt_cos (ξ * t)).comp t hmul |>.div_const (2 * T * ξ ^ 2)
    have hcomb := (hlin.mul hsin).sub hcos
    refine hcomb.congr_deriv ?_
    have hTne : T ≠ 0 := hT.ne'
    simp only [zero_sub, mul_one]
    field_simp [hTne, hξ]
    ring
  have hcont : Continuous (fun t : ℝ => (1 - t / (2 * T)) * Real.cos (ξ * t)) := by
    exact (continuous_const.sub (continuous_id.div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  have hTne : T ≠ 0 := hT.ne'
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_div]
  rw [show ξ * (2 * T) = 2 * T * ξ by ring]
  field_simp [hTne, hξ]
  ring

private lemma fejer_cos_nonneg {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    0 ≤ ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t) := by
  rw [fejer_cos_integral_eq_two_mul hT ξ]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [fejer_cos_half_eval_zero hT]
    linarith
  · rw [fejer_cos_half_eval_ne_zero hT hξ]
    have hcos : Real.cos (2 * T * ξ) ≤ 1 := Real.cos_le_one _
    have hden : 0 < 2 * T * ξ ^ 2 := by positivity
    have hfrac : 0 ≤ (1 - Real.cos (2 * T * ξ)) / (2 * T * ξ ^ 2) :=
      div_nonneg (by linarith) hden.le
    linarith

private lemma fejer_cos_le_two_mul {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t) ≤ 2 * T := by
  rw [fejer_cos_integral_eq_two_mul hT ξ]
  have hcont1 : Continuous (fun t : ℝ => (1 - t / (2 * T)) * Real.cos (ξ * t)) :=
    (continuous_const.sub (continuous_id.div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont2 : Continuous (fun t : ℝ => (1 - t / (2 * T)) * Real.cos (0 * t)) :=
    (continuous_const.sub (continuous_id.div_const _)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hmono :
      ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (ξ * t) ≤
      ∫ t in (0 : ℝ)..(2 * T), (1 - t / (2 * T)) * Real.cos (0 * t) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) (fun t ht => ?_)
    simp only [zero_mul, Real.cos_zero, mul_one]
    have hK : 0 ≤ 1 - t / (2 * T) := by
      have : t / (2 * T) ≤ 1 := (div_le_one (by linarith)).mpr ht.2
      linarith
    have hcos : Real.cos (ξ * t) ≤ 1 := Real.cos_le_one _
    nlinarith
  rw [fejer_cos_half_eval_zero hT] at hmono
  linarith

private lemma fejer_cos_le_inv_sq {T ξ : ℝ} (hT : 0 < T) (hξ : ξ ≠ 0) :
    ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t) ≤ 2 / (T * ξ ^ 2) := by
  rw [fejer_cos_integral_eq_two_mul hT ξ, fejer_cos_half_eval_ne_zero hT hξ]
  have hcos : -1 ≤ Real.cos (2 * T * ξ) := Real.neg_one_le_cos _
  have hden : 0 < T * ξ ^ 2 := by positivity
  have heq : 2 * ((1 - Real.cos (2 * T * ξ)) / (2 * T * ξ ^ 2)) =
      (1 - Real.cos (2 * T * ξ)) / (T * ξ ^ 2) := by
    have hTne : T ≠ 0 := hT.ne'
    field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private lemma fejer_cos_even (T ξ : ℝ) :
    ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.cos ((-ξ) * t) =
      ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t) := by
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [neg_mul, Real.cos_neg]

private lemma norm_sq_dirichlet_eq (I : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ I, c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))‖ ^ 2 =
      ∑ m ∈ I, ∑ n ∈ I,
        ((c m * starRingEnd ℂ (c n)).re *
            Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) -
          (c m * starRingEnd ℂ (c n)).im *
            Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) := by
  let a : ℕ → ℂ := fun n => c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))
  have hnorm : ‖∑ n ∈ I, a n‖ ^ 2 = ((∑ m ∈ I, a m) * starRingEnd ℂ (∑ n ∈ I, a n)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnorm, map_sum, Finset.sum_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  dsimp only [a]
  rw [map_mul, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) =
      Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ) := by
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj]
  let θ : ℝ := (Real.log (n : ℝ) - Real.log (m : ℝ)) * t
  have hprod :
      c m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ))) *
        (starRingEnd ℂ (c n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) =
      (c m * starRingEnd ℂ (c n)) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have hmul :
        c m * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ))) *
          (starRingEnd ℂ (c n) * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) =
        (c m * starRingEnd ℂ (c n)) *
          (Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    dsimp only [θ]
    push_cast
    ring
  rw [hprod, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma abs_log_sub_ge {X : ℝ} (hX : 1 ≤ X) {m n : ℕ}
    (hm : m ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) (hn : n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) :
    |(n : ℝ) - (m : ℝ)| / (2 * X) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
  have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : X ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hceil (Finset.mem_Icc.mp hm).1))
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans hceil (Finset.mem_Icc.mp hn).1))
  have hm_le : (m : ℝ) ≤ 2 * X := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2)
    (Nat.floor_le (by linarith))
  have hn_le : (n : ℝ) ≤ 2 * X := le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2)
    (Nat.floor_le (by linarith))
  rcases lt_trichotomy m n with hlt | heq | hgt
  · have hlt' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
    have hlog_pos : 0 ≤ Real.log (n : ℝ) - Real.log (m : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hm_pos hlt'.le)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hlog_pos]
    have h1 : Real.log ((m : ℝ) / (n : ℝ)) ≤ (m : ℝ) / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hn_pos)
    rw [Real.log_div hm_pos.ne' hn_pos.ne'] at h1
    have h2 : ((n : ℝ) - (m : ℝ)) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
      have : ((n : ℝ) - (m : ℝ)) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have h3 : ((n : ℝ) - (m : ℝ)) / (2 * X) ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hn_pos hn_le
    linarith
  · subst heq
    simp
  · have hgt' : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hgt
    have hlog_neg : Real.log (n : ℝ) - Real.log (m : ℝ) ≤ 0 :=
      sub_nonpos.mpr (Real.log_le_log hn_pos hgt'.le)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hlog_neg]
    have h1 : Real.log ((n : ℝ) / (m : ℝ)) ≤ (n : ℝ) / (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    rw [Real.log_div hn_pos.ne' hm_pos.ne'] at h1
    have h2 : ((m : ℝ) - (n : ℝ)) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
      have : ((m : ℝ) - (n : ℝ)) / (m : ℝ) = 1 - (n : ℝ) / (m : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
    have h3 : ((m : ℝ) - (n : ℝ)) / (2 * X) ≤ ((m : ℝ) - (n : ℝ)) / (m : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hm_pos hm_le
    have hneg : -((n : ℝ) - (m : ℝ)) / (2 * X) = ((m : ℝ) - (n : ℝ)) / (2 * X) := by ring
    linarith

private lemma sum_inv_sq_tail_aux (L : ℕ) (hL : 1 ≤ L) :
    ∀ d : ℕ, ∑ k ∈ Finset.Icc (L + 1) (L + d), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      1 / (L : ℝ) - 1 / ((L + d : ℕ) : ℝ) := by
  intro d
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hIcc : Finset.Icc (L + 1) (L + (d + 1)) =
        insert (L + d + 1) (Finset.Icc (L + 1) (L + d)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : L + d + 1 ∉ Finset.Icc (L + 1) (L + d) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hstep : (1 : ℝ) / ((L + d + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((L + d : ℕ) : ℝ) - 1 / ((L + (d + 1) : ℕ) : ℝ) := by
      have ha : (0 : ℝ) < ((L + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb : (0 : ℝ) < ((L + d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((L + (d + 1) : ℕ) : ℝ) = ((L + d + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hdiff : 1 / ((L + d : ℕ) : ℝ) - 1 / ((L + d + 1 : ℕ) : ℝ) =
          1 / (((L + d : ℕ) : ℝ) * ((L + d + 1 : ℕ) : ℝ)) := by
        have h1 : ((L + d + 1 : ℕ) : ℝ) - ((L + d : ℕ) : ℝ) = 1 := by push_cast; ring
        field_simp [ha.ne', hb.ne']
        linarith
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
      have hle : ((L + d : ℕ) : ℝ) ≤ ((L + d + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (L + d)
      nlinarith
    linarith

private lemma sum_inv_sq_tail (L N : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.Icc (L + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
  by_cases hLN : L ≤ N
  · have haux := sum_inv_sq_tail_aux L hL (N - L)
    rw [Nat.add_sub_cancel' hLN] at haux
    have hnonneg : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have hempty : Finset.Icc (L + 1) N = ∅ := by
      ext k
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    positivity

private lemma nat_dist_eq_mem_pair (m n k : ℕ) (h : Nat.dist n m = k) :
    n ∈ ({m + k, m - k} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [Nat.dist] at h
  omega

private lemma row_sum_fejer_bound {X T : ℝ} (hX : 1 ≤ X) (hT : 0 < T) {m : ℕ}
    (hm : m ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) :
    ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      (∫ t in (-2 * T)..(2 * T),
        (1 - |t| / (2 * T)) * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) ≤
      6 * T + 16 * X := by
  let I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  let Φ : ℝ → ℝ := fun ξ =>
    ∫ t in (-2 * T)..(2 * T), (1 - |t| / (2 * T)) * Real.cos (ξ * t)
  let L : ℕ := ⌊2 * X / T⌋₊ + 1
  have hL_ge1 : 1 ≤ L := Nat.le_add_left 1 _
  have hL_gt : 2 * X / T < (L : ℝ) := by
    dsimp only [L]
    push_cast
    exact Nat.lt_floor_add_one (2 * X / T)
  have hL_le : (L : ℝ) ≤ 2 * X / T + 1 := by
    dsimp only [L]
    push_cast
    have hdiv_nn : 0 ≤ 2 * X / T := div_nonneg (by linarith) hT.le
    have := Nat.floor_le hdiv_nn
    linarith
  let I_near := I.filter (fun n => Nat.dist n m ≤ L)
  let I_far := I.filter (fun n => ¬ Nat.dist n m ≤ L)
  have hsplit : ∑ n ∈ I, Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) =
      (∑ n ∈ I_near, Φ (Real.log (n : ℝ) - Real.log (m : ℝ))) +
      (∑ n ∈ I_far, Φ (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
    exact (Finset.sum_filter_add_sum_filter_not I (fun n => Nat.dist n m ≤ L) _).symm
  have hnear_card : I_near.card ≤ 2 * L + 1 := by
    have hsub : I_near ⊆ insert m ((Finset.Icc 1 L).biUnion (fun k => {m + k, m - k})) := by
      intro n hn
      have hdist : Nat.dist n m ≤ L := (Finset.mem_filter.mp hn).2
      by_cases hnm : n = m
      · rw [hnm]
        exact Finset.mem_insert_self m _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
        refine ⟨Nat.dist n m, Finset.mem_Icc.mpr ⟨?_, hdist⟩, nat_dist_eq_mem_pair m n _ rfl⟩
        rw [Nat.dist]
        omega
    calc I_near.card
        ≤ (insert m ((Finset.Icc 1 L).biUnion (fun k => {m + k, m - k}))).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 L).biUnion (fun k => {m + k, m - k})).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ k ∈ Finset.Icc 1 L, ({m + k, m - k} : Finset ℕ).card) + 1 := by
          gcongr
          exact Finset.card_biUnion_le
      _ ≤ (∑ _k ∈ Finset.Icc 1 L, 2) + 1 := by
          gcongr
          exact le_trans (Finset.card_insert_le _ _) (by simp)
      _ = 2 * L + 1 := by
          simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          omega
  have hnear_sum : ∑ n ∈ I_near, Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 6 * T + 8 * X := by
    calc ∑ n ∈ I_near, Φ (Real.log (n : ℝ) - Real.log (m : ℝ))
        ≤ ∑ _n ∈ I_near, (2 * T) :=
          Finset.sum_le_sum (fun n _ => fejer_cos_le_two_mul hT _)
      _ = (I_near.card : ℝ) * (2 * T) := by simp [nsmul_eq_mul]
      _ ≤ ((2 * L + 1 : ℕ) : ℝ) * (2 * T) := by
          gcongr
      _ ≤ (2 * (2 * X / T + 1) + 1) * (2 * T) := by
          push_cast
          nlinarith
      _ = 6 * T + 8 * X := by
          field_simp [hT.ne']
          ring
  let N : ℕ := ⌊2 * X⌋₊
  have hfar_sum : ∑ n ∈ I_far, Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 8 * X := by
    have hstep1 : ∑ n ∈ I_far, Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤
        ∑ n ∈ I_far, (8 * X ^ 2 / (T * ((Nat.dist n m : ℕ) : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
      have hdist_gt : L < Nat.dist n m := Nat.lt_of_not_le (Finset.mem_filter.mp hn).2
      have hdist_pos : (0 : ℝ) < (Nat.dist n m : ℝ) := Nat.cast_pos.mpr (by omega)
      have habs_eq : |(n : ℝ) - (m : ℝ)| = (Nat.dist n m : ℝ) := by
        rw [Nat.dist]
        by_cases hle : m ≤ n
        · have hnm : m - n = 0 := Nat.sub_eq_zero_of_le hle
          rw [hnm, add_zero, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
          rw [Nat.cast_sub hle]
        · have hle' : n ≤ m := Nat.le_of_not_le hle
          have hnm : n - m = 0 := Nat.sub_eq_zero_of_le hle'
          rw [hnm, zero_add, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle'))]
          rw [Nat.cast_sub hle']
          ring
      have hlog_ge : (Nat.dist n m : ℝ) / (2 * X) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
        rw [← habs_eq]
        exact abs_log_sub_ge hX hm hnI
      have hlog_pos : 0 < |Real.log (n : ℝ) - Real.log (m : ℝ)| :=
        lt_of_lt_of_le (div_pos hdist_pos (by linarith)) hlog_ge
      have hlog_ne : Real.log (n : ℝ) - Real.log (m : ℝ) ≠ 0 := abs_pos.mp hlog_pos
      have hsq : ((Nat.dist n m : ℝ) / (2 * X)) ^ 2 ≤ (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 := by
        rw [← sq_abs (Real.log (n : ℝ) - Real.log (m : ℝ))]
        exact pow_le_pow_left₀ (div_nonneg hdist_pos.le (by linarith)) hlog_ge 2
      have hinv := fejer_cos_le_inv_sq hT hlog_ne
      have hden_le : T * ((Nat.dist n m : ℝ) / (2 * X)) ^ 2 ≤
          T * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hT.le
      have hden_pos : 0 < T * ((Nat.dist n m : ℝ) / (2 * X)) ^ 2 := by positivity
      have hbound : 2 / (T * (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2) ≤
          2 / (T * ((Nat.dist n m : ℝ) / (2 * X)) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      have halg : 2 / (T * ((Nat.dist n m : ℝ) / (2 * X)) ^ 2) =
          8 * X ^ 2 / (T * (Nat.dist n m : ℝ) ^ 2) := by
        have hXne : X ≠ 0 := by linarith
        field_simp [hT.ne', hdist_pos.ne', hXne]
        ring
      linarith
    have hmaps : ∀ n ∈ I_far, Nat.dist n m ∈ Finset.Icc (L + 1) N := by
      intro n hn
      have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
      have hdist_gt : L < Nat.dist n m := Nat.lt_of_not_le (Finset.mem_filter.mp hn).2
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hnI).2
      have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      rw [Nat.dist]
      omega
    have hfib := (Finset.sum_fiberwise_of_maps_to hmaps
      (fun n => 8 * X ^ 2 / (T * ((Nat.dist n m : ℕ) : ℝ) ^ 2))).symm
    have hfib_le :
        ∑ k ∈ Finset.Icc (L + 1) N,
          ∑ n ∈ I_far with Nat.dist n m = k,
            (8 * X ^ 2 / (T * ((Nat.dist n m : ℕ) : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.Icc (L + 1) N, (16 * X ^ 2 / T) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hsub : (I_far.filter (fun n => Nat.dist n m = k)) ⊆ ({m + k, m - k} : Finset ℕ) := by
        intro n hn
        exact nat_dist_eq_mem_pair m n k (Finset.mem_filter.mp hn).2
      have hcard : (I_far.filter (fun n => Nat.dist n m = k)).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
      have hcongr :
          ∑ n ∈ I_far with Nat.dist n m = k, (8 * X ^ 2 / (T * ((Nat.dist n m : ℕ) : ℝ) ^ 2)) =
          ((I_far.filter (fun n => Nat.dist n m = k)).card : ℝ) *
            (8 * X ^ 2 / (T * (k : ℝ) ^ 2)) := by
        rw [Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2])]
        simp [nsmul_eq_mul]
      rw [hcongr]
      have hnonneg : 0 ≤ 8 * X ^ 2 / (T * (k : ℝ) ^ 2) := by positivity
      have h1 : ((I_far.filter (fun n => Nat.dist n m = k)).card : ℝ) *
          (8 * X ^ 2 / (T * (k : ℝ) ^ 2)) ≤ 2 * (8 * X ^ 2 / (T * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg
      have h2 : 2 * (8 * X ^ 2 / (T * (k : ℝ) ^ 2)) =
          (16 * X ^ 2 / T) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
      linarith
    have htail :
        ∑ k ∈ Finset.Icc (L + 1) N, (16 * X ^ 2 / T) * ((1 : ℝ) / (k : ℝ) ^ 2) ≤ 8 * X := by
      rw [← Finset.mul_sum]
      have hsum := sum_inv_sq_tail L N hL_ge1
      have hcoef : 0 ≤ 16 * X ^ 2 / T := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsum hcoef
      have hinv : 1 / (L : ℝ) ≤ T / (2 * X) := by
        have hpos : 0 < 2 * X / T := by positivity
        have := one_div_le_one_div_of_le hpos hL_gt.le
        simpa [one_div_div] using this
      have h2 : (16 * X ^ 2 / T) * (1 / (L : ℝ)) ≤ (16 * X ^ 2 / T) * (T / (2 * X)) :=
        mul_le_mul_of_nonneg_left hinv hcoef
      have h3 : (16 * X ^ 2 / T) * (T / (2 * X)) = 8 * X := by
        have hXne : X ≠ 0 := by linarith
        field_simp [hT.ne', hXne]
        ring
      linarith
    linarith
  dsimp only [I, Φ] at hsplit hnear_sum hfar_sum
  linarith

private lemma dirichlet_poly_mvt {X T : ℝ} (hX : 1 ≤ X) (hT : 0 < T) (c : ℕ → ℂ) :
    ∫ t in (-T)..T,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
        c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))‖ ^ 2 ≤
      (12 * T + 32 * X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, ‖c n‖ ^ 2 := by
  let I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  let G : ℝ → ℝ := fun t =>
    ‖∑ n ∈ I, c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))‖ ^ 2
  let K : ℝ → ℝ := fun t => 1 - |t| / (2 * T)
  have hG_cont : Continuous G := continuous_dirichlet_exp I c
  have hK_cont : Continuous K := continuous_const.sub (continuous_abs.div_const _)
  have hKG_cont : Continuous (fun t => K t * G t) := hK_cont.mul hG_cont
  have hhalf_le : (1 / 2 : ℝ) * (∫ t in (-T)..T, G t) ≤ ∫ t in (-T)..T, K t * G t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul hG_cont).intervalIntegrable _ _)
      (hKG_cont.intervalIntegrable _ _) (fun t ht => ?_)
    have habs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hK_ge : (1 / 2 : ℝ) ≤ K t := by
      dsimp only [K]
      have : |t| / (2 * T) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    exact mul_le_mul_of_nonneg_right hK_ge (sq_nonneg _)
  have hinner_le_outer : ∫ t in (-T)..T, K t * G t ≤ ∫ t in (-2 * T)..(2 * T), K t * G t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := -2 * T) (b := -T) (c := T)
      (hKG_cont.intervalIntegrable _ _) (hKG_cont.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := -2 * T) (b := T) (c := 2 * T)
      (hKG_cont.intervalIntegrable _ _) (hKG_cont.intervalIntegrable _ _)
    have hleft_nn : 0 ≤ ∫ t in (-2 * T)..(-T), K t * G t := by
      refine intervalIntegral.integral_nonneg (by linarith) (fun t ht => ?_)
      refine mul_nonneg ?_ (sq_nonneg _)
      dsimp only [K]
      have habs : |t| ≤ 2 * T := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have : |t| / (2 * T) ≤ 1 := (div_le_one (by linarith)).mpr habs
      linarith
    have hright_nn : 0 ≤ ∫ t in T..(2 * T), K t * G t := by
      refine intervalIntegral.integral_nonneg (by linarith) (fun t ht => ?_)
      refine mul_nonneg ?_ (sq_nonneg _)
      dsimp only [K]
      have habs : |t| ≤ 2 * T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have : |t| / (2 * T) ≤ 1 := (div_le_one (by linarith)).mpr habs
      linarith
    linarith
  let Φ : ℝ → ℝ := fun ξ =>
    ∫ t in (-2 * T)..(2 * T), K t * Real.cos (ξ * t)
  have hexpand : ∫ t in (-2 * T)..(2 * T), K t * G t =
      ∑ m ∈ I, ∑ n ∈ I, (c m * starRingEnd ℂ (c n)).re *
        Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
    have hpt : (fun t => K t * G t) =
        fun t => ∑ m ∈ I, ∑ n ∈ I,
          (K t * ((c m * starRingEnd ℂ (c n)).re *
              Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) -
            (c m * starRingEnd ℂ (c n)).im *
              Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
      ext t
      dsimp only [G]
      rw [norm_sq_dirichlet_eq I c t, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
    rw [hpt, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl (fun n _ => ?_)
        have hterm :
            (fun t => K t * ((c m * starRingEnd ℂ (c n)).re *
                Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) -
              (c m * starRingEnd ℂ (c n)).im *
                Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) =
            (fun t => (c m * starRingEnd ℂ (c n)).re *
                (K t * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t)) -
              (c m * starRingEnd ℂ (c n)).im *
                (K t * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) := by
          ext t; ring
        rw [hterm]
        have hc1 : Continuous (fun t => (c m * starRingEnd ℂ (c n)).re *
            (K t * Real.cos ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) :=
          continuous_const.mul (hK_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
        have hc2 : Continuous (fun t => (c m * starRingEnd ℂ (c n)).im *
            (K t * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t))) :=
          continuous_const.mul (hK_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
        rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hsin0 : ∫ t in (-2 * T)..(2 * T),
            K t * Real.sin ((Real.log (n : ℝ) - Real.log (m : ℝ)) * t) = 0 :=
          fejer_sin_integral_zero T (Real.log (n : ℝ) - Real.log (m : ℝ))
        rw [hsin0, mul_zero, sub_zero]
      · intro n _
        exact (hK_cont.mul ((continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          (continuous_const.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    · intro m _
      exact (continuous_finsetSum I (fun n _ =>
        hK_cont.mul ((continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub
          (continuous_const.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))).intervalIntegrable _ _
  have hschur :
      ∑ m ∈ I, ∑ n ∈ I, (c m * starRingEnd ℂ (c n)).re *
          Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤
      ∑ m ∈ I, ‖c m‖ ^ 2 * ∑ n ∈ I, Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
    have h1 :
        ∑ m ∈ I, ∑ n ∈ I, (c m * starRingEnd ℂ (c n)).re *
            Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤
        ∑ m ∈ I, ∑ n ∈ I, ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) *
            Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
      refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => ?_))
      have hre : (c m * starRingEnd ℂ (c n)).re ≤ (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2 := by
        have hle1 : (c m * starRingEnd ℂ (c n)).re ≤ ‖c m * starRingEnd ℂ (c n)‖ :=
          Complex.re_le_norm _
        have hle2 : ‖c m * starRingEnd ℂ (c n)‖ = ‖c m‖ * ‖c n‖ := by
          rw [norm_mul, Complex.norm_conj]
        have hle3 : ‖c m‖ * ‖c n‖ ≤ (‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖c m‖ - ‖c n‖)]
        linarith
      exact mul_le_mul_of_nonneg_right hre (fejer_cos_nonneg hT _)
    have h2 :
        ∑ m ∈ I, ∑ n ∈ I, ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) *
            Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) =
        ∑ m ∈ I, ‖c m‖ ^ 2 * ∑ n ∈ I, Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) := by
      have hsplit2 :
          (∑ m ∈ I, ∑ n ∈ I, ((‖c m‖ ^ 2 + ‖c n‖ ^ 2) / 2) *
              Φ (Real.log (n : ℝ) - Real.log (m : ℝ))) =
          (∑ m ∈ I, ∑ n ∈ I, (‖c m‖ ^ 2 / 2) * Φ (Real.log (n : ℝ) - Real.log (m : ℝ))) +
          (∑ m ∈ I, ∑ n ∈ I, (‖c n‖ ^ 2 / 2) * Φ (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun n _ => by ring)
      rw [hsplit2]
      have hswap :
          (∑ m ∈ I, ∑ n ∈ I, (‖c n‖ ^ 2 / 2) * Φ (Real.log (n : ℝ) - Real.log (m : ℝ))) =
          (∑ m ∈ I, ∑ n ∈ I, (‖c m‖ ^ 2 / 2) * Φ (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
        congr 1
        dsimp only [Φ, K]
        rw [show Real.log (m : ℝ) - Real.log (n : ℝ) = -(Real.log (n : ℝ) - Real.log (m : ℝ)) by ring]
        exact fejer_cos_even T _
      rw [hswap, ← two_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    linarith
  have hrow :
      ∑ m ∈ I, ‖c m‖ ^ 2 * ∑ n ∈ I, Φ (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤
      (6 * T + 16 * X) * ∑ m ∈ I, ‖c m‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hb := row_sum_fejer_bound hX hT hm
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖c m‖)
    linarith
  linarith

private lemma large_T_bound {X P₁ Q₁ T M : ℝ}
    (hX : 3 ≤ X) (hP₁ : 3 ≤ P₁) (hPQ : P₁ ≤ Q₁) (hM : 1 ≤ M)
    (hT_ge : X * P₁ ^ (1 / 12 : ℝ) / Q₁ ≤ T)
    (S : Set ℕ) (f : ℕ → ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    ∫ t in (-T)..T,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
        S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2 ≤
      88 * (T / (X / Q₁) + 1) *
        (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
          1 / Real.log X ^ (1 / 50 : ℝ)) := by
  have hXpos : 0 < X := by linarith
  have hP₁pos : 0 < P₁ := by linarith
  have hQ₁pos : 0 < Q₁ := by linarith
  have hP₁_rpow_pos : 0 < P₁ ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hP₁pos _
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT_ge
  let I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  let c : ℕ → ℂ := fun n => S.indicator f n * ((n : ℝ)⁻¹ : ℂ)
  have heq :
      ∫ t in (-T)..T,
        ‖∑ n ∈ I, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2 =
      ∫ t in (-T)..T,
        ‖∑ n ∈ I, c n * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)))‖ ^ 2 := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    congr 2
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : X ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hceil (Finset.mem_Icc.mp hn).1)
    dsimp only [c]
    rw [cpow_neg_one_add_I_mul hn_pos t]
    ring
  rw [heq]
  have hmvt := dirichlet_poly_mvt (by linarith : (1 : ℝ) ≤ X) hTpos c
  have hsum_c : ∑ n ∈ I, ‖c n‖ ^ 2 ≤ 2 / X := by
    have hterm : ∀ n ∈ I, ‖c n‖ ^ 2 ≤ 1 / X ^ 2 := by
      intro n hn
      have hnX : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      dsimp only [c]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_pos]
      have hind : ‖S.indicator f n‖ ≤ 1 := by
        by_cases hmem : n ∈ S
        · rw [Set.indicator_of_mem hmem]
          exact hf n
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          norm_num
      have h1 : ‖S.indicator f n‖ * (n : ℝ)⁻¹ ≤ 1 * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hind (inv_nonneg.mpr hn_pos.le)
      have h2 : (n : ℝ)⁻¹ ≤ X⁻¹ := inv_anti₀ hXpos hnX
      have h3 : ‖S.indicator f n‖ * (n : ℝ)⁻¹ ≤ X⁻¹ := by linarith
      have h4 : (‖S.indicator f n‖ * (n : ℝ)⁻¹) ^ 2 ≤ (X⁻¹) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hn_pos.le)) h3 2
      simpa [inv_pow, one_div] using h4
    have hcard : (I.card : ℝ) ≤ 2 * X := by
      dsimp only [I]
      rw [Nat.card_Icc]
      by_cases hle : ⌈X⌉₊ ≤ ⌊2 * X⌋₊ + 1
      · rw [Nat.cast_sub hle]
        push_cast
        have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
        have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
        linarith
      · have : ⌊2 * X⌋₊ + 1 - ⌈X⌉₊ = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
        rw [this]
        push_cast
        linarith
    calc ∑ n ∈ I, ‖c n‖ ^ 2
        ≤ ∑ _n ∈ I, (1 / X ^ 2) := Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (1 / X ^ 2) := by simp [nsmul_eq_mul]
      _ ≤ (2 * X) * (1 / X ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 / X := by
          field_simp [hXpos.ne']
  have h1 : (12 * T + 32 * X) * ∑ n ∈ I, ‖c n‖ ^ 2 ≤ 24 * (T / X) + 64 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_c (by linarith : (0 : ℝ) ≤ 12 * T + 32 * X)
    have halg : (12 * T + 32 * X) * (2 / X) = 24 * (T / X) + 64 := by
      field_simp [hXpos.ne']
      ring
    linarith
  have hlogQ_ge1 : 1 ≤ Real.log Q₁ := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hQ : Real.exp 1 ≤ Q₁ := by linarith
    have := Real.log_le_log (Real.exp_pos 1) hQ
    simpa [Real.log_exp] using this
  have hlogQ_rpow : 1 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hlogQ_ge1 (by norm_num)
  have hP₁_rpow_le : P₁ ^ (1 / 12 : ℝ) ≤ Q₁ := by
    have h1 : P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hE_ge :
      Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) ≤
      Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
        1 / Real.log X ^ (1 / 50 : ℝ) := by
    have hA : 0 ≤ Real.exp (-M) * M := by positivity
    have hB : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
    linarith
  let B : ℝ := (T / (X / Q₁) + 1) *
    (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
      1 / Real.log X ^ (1 / 50 : ℝ))
  have hB_ge_core :
      (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) ≤ B := by
    dsimp only [B]
    have hTfrac_nn : 0 ≤ T / (X / Q₁) := by positivity
    have hcore_nn : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by positivity
    calc (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))
        ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hcore_nn
      _ ≤ (T / (X / Q₁) + 1) *
          (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
            1 / Real.log X ^ (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left hE_ge (by linarith)
  have hB_ge_one : 1 ≤ B := by
    have hratio : 1 ≤ (T * Q₁) / (X * P₁ ^ (1 / 12 : ℝ)) := by
      rw [one_le_div (mul_pos hXpos hP₁_rpow_pos)]
      have hmul := mul_le_mul_of_nonneg_right hT_ge hQ₁pos.le
      have halg : X * P₁ ^ (1 / 12 : ℝ) / Q₁ * Q₁ = X * P₁ ^ (1 / 12 : ℝ) :=
        div_mul_cancel₀ _ hQ₁pos.ne'
      linarith
    have hcore_eq : (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) =
        ((T * Q₁) / (X * P₁ ^ (1 / 12 : ℝ))) * Real.log Q₁ ^ (1 / 3 : ℝ) := by
      field_simp [hXpos.ne', hQ₁pos.ne', hP₁_rpow_pos.ne']
    have hprod : 1 ≤ ((T * Q₁) / (X * P₁ ^ (1 / 12 : ℝ))) * Real.log Q₁ ^ (1 / 3 : ℝ) := by
      nlinarith
    linarith
  have hB_ge_TX : T / X ≤ B := by
    have hratio : 1 ≤ Q₁ / P₁ ^ (1 / 12 : ℝ) := (one_le_div hP₁_rpow_pos).mpr hP₁_rpow_le
    have hcore_eq : (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) =
        (T / X) * ((Q₁ / P₁ ^ (1 / 12 : ℝ)) * Real.log Q₁ ^ (1 / 3 : ℝ)) := by
      field_simp [hXpos.ne', hQ₁pos.ne', hP₁_rpow_pos.ne']
    have hfac : 1 ≤ (Q₁ / P₁ ^ (1 / 12 : ℝ)) * Real.log Q₁ ^ (1 / 3 : ℝ) := by
      nlinarith
    have hprod : T / X ≤ (T / X) * ((Q₁ / P₁ ^ (1 / 12 : ℝ)) * Real.log Q₁ ^ (1 / 3 : ℝ)) := by
      nlinarith [div_nonneg hTpos.le hXpos.le]
    linarith
  have h88 : 24 * (T / X) + 64 ≤ 88 * B := by linarith
  have hfinal :
      88 * B = 88 * (T / (X / Q₁) + 1) *
        (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
          1 / Real.log X ^ (1 / 50 : ℝ)) := by
    dsimp only [B]
    ring
  linarith

def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∫ t in (-(X / Q₁))..(X / Q₁),
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
        1 / Real.log X ^ (1 / 50 : ℝ))

def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → X / Q₁ ≤ T → T ≤ X * P₁ ^ (1 / 12 : ℝ) / Q₁ →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    (∫ t in (-T)..(-(X / Q₁)),
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) +
    (∫ t in (X / Q₁)..T,
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) ≤
      C * (T / (X / Q₁)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
        1 / Real.log X ^ (1 / 50 : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C₁, P₀₁, X₁₁, hC₁, hH₁⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hH₂⟩
  refine ⟨C₁ + C₂ + 88, max (max P₀₁ P₀₂) 3, max (max X₁₁ X₁₂) 3, by linarith, ?_⟩
  intro X P₁ Q₁ T hX hP₁ hlogQ hPQ hQexp hT S f hf1 hfmul hfbound M hM hdist
  have hX1 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hP1 : P₀₁ ≤ P₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₁
  have hP2 : P₀₂ ≤ P₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP₁
  have hP3 : (3 : ℝ) ≤ P₁ := le_trans (le_max_right _ _) hP₁
  have hXpos : 0 < X := by linarith
  have hQ₁pos : 0 < Q₁ := by linarith
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ X)
    simpa [Real.log_exp] using this
  have hlogQ_pos : 0 < Real.log Q₁ := Real.log_pos (by linarith)
  have hlogX_pos : 0 < Real.log X := by linarith
  let E : ℝ := Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + Real.exp (-M) * M +
    1 / Real.log X ^ (1 / 50 : ℝ)
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hTfrac_nn : 0 ≤ T / (X / Q₁) := by positivity
  by_cases hT_large : X * P₁ ^ (1 / 12 : ℝ) / Q₁ ≤ T
  · have hbound := large_T_bound hX3 hP3 hPQ hM hT_large S f hfbound
    have hfac_nn : 0 ≤ (T / (X / Q₁) + 1) * E := mul_nonneg (by linarith) hE_nn
    have hC_ge : 88 * (T / (X / Q₁) + 1) * E ≤ (C₁ + C₂ + 88) * (T / (X / Q₁) + 1) * E := by
      have : 88 * ((T / (X / Q₁) + 1) * E) ≤ (C₁ + C₂ + 88) * ((T / (X / Q₁) + 1) * E) :=
        mul_le_mul_of_nonneg_right (by linarith) hfac_nn
      linarith
    exact le_trans hbound hC_ge
  · have hT_small : T ≤ X * P₁ ^ (1 / 12 : ℝ) / Q₁ := le_of_not_ge hT_large
    have hcenter := hH₁ X P₁ Q₁ hX1 hP1 hlogQ hPQ hQexp f hf1 hfmul hfbound M hM hdist
    have hcont := continuous_dirichlet_cpow (by linarith : (1 : ℝ) ≤ X) S f
    let F : ℝ → ℝ := fun t =>
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
        S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2
    by_cases hT_le_XQ : T ≤ X / Q₁
    · have h1 := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (a := -(X / Q₁)) (b := -T) (c := T)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (a := -(X / Q₁)) (b := T) (c := X / Q₁)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have hleft_nn : 0 ≤ ∫ t in (-(X / Q₁))..(-T), F t :=
        intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
      have hright_nn : 0 ≤ ∫ t in T..(X / Q₁), F t :=
        intervalIntegral.integral_nonneg hT_le_XQ (fun _ _ => sq_nonneg _)
      have hmono : ∫ t in (-T)..T, F t ≤ ∫ t in (-(X / Q₁))..(X / Q₁), F t := by
        dsimp only [F] at hleft_nn hright_nn ⊢
        linarith
      have hC_ge : C₁ * E ≤ (C₁ + C₂ + 88) * (T / (X / Q₁) + 1) * E := by
        have hstep1 : C₁ * E ≤ C₁ * ((T / (X / Q₁) + 1) * E) := by
          have : E ≤ (T / (X / Q₁) + 1) * E := by nlinarith
          exact mul_le_mul_of_nonneg_left this hC₁.le
        have hstep2 : C₁ * ((T / (X / Q₁) + 1) * E) ≤
            (C₁ + C₂ + 88) * ((T / (X / Q₁) + 1) * E) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hE_nn)
        linarith
      exact le_trans (le_trans hmono hcenter) hC_ge
    · have hXQ_le_T : X / Q₁ ≤ T := le_of_not_ge hT_le_XQ
      have houter := hH₂ X P₁ Q₁ T hX2 hP2 hlogQ hPQ hQexp hXQ_le_T hT_small
        f hf1 hfmul hfbound M hM hdist
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (a := -T) (b := -(X / Q₁)) (c := X / Q₁)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume) (a := -T) (b := X / Q₁) (c := T)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have hsum_eq :
          ∫ t in (-T)..T, F t =
          (∫ t in (-(X / Q₁))..(X / Q₁), F t) +
          ((∫ t in (-T)..(-(X / Q₁)), F t) + (∫ t in (X / Q₁)..T, F t)) := by
        dsimp only [F]
        linarith
      have hcomb :
          C₁ * E + C₂ * (T / (X / Q₁)) * E ≤ (C₁ + C₂ + 88) * (T / (X / Q₁) + 1) * E := by
        have hE1 : 0 ≤ C₁ * (T / (X / Q₁)) * E := by
          exact mul_nonneg (mul_nonneg hC₁.le hTfrac_nn) hE_nn
        have hE2 : 0 ≤ C₂ * E := mul_nonneg hC₂.le hE_nn
        have hE3 : 0 ≤ 88 * (T / (X / Q₁) + 1) * E :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE_nn
        linarith
      dsimp only [F, E] at hsum_eq hcenter houter hcomb ⊢
      linarith

end OMA.R_Erdos67_erdos_67_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
