import OMAReductions.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Critical-line zeros from two close observations

The functional equations put the completed product on a fixed real line.
The Euler limit formula for Gamma bounds its change of phase by one radian
over an interval of width at most 1/16 and height at most 8192. Thus the
real part of the uncompleted cross product detects an actual sign change
of the completed product after rotation by its left endpoint.
-/

open Filter Set Finset Complex DirichletCharacter
open scoped Topology ComplexConjugate

namespace A263979Certificate

private noncomputable def z (t : ℝ) : ℂ := ⟨1/2, t⟩

/-- The phase of the Euler approximation to the completed Gamma factor. -/
private noncomputable def phase (n : ℕ) (t : ℝ) : ℝ :=
  t * Real.log ((n : ℝ) / Real.pi) -
    ∑ j ∈ Finset.range (n + 1), Real.arctan (t / ((j : ℝ) + 1/2))

private noncomputable def slope (j : ℕ) (t : ℝ) : ℝ :=
  ((j : ℝ) + 1/2) / (((j : ℝ) + 1/2)^2 + t^2)

private lemma phase_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (phase n)
      (Real.log ((n : ℝ) / Real.pi) - ∑ j ∈ Finset.range (n+1), slope j t) t := by
  have left := (hasDerivAt_id t).mul_const (Real.log ((n : ℝ)/Real.pi))
  have right : HasDerivAt (fun u => ∑ j ∈ Finset.range (n+1),
      Real.arctan (u / ((j : ℝ) + 1/2)))
      (∑ j ∈ Finset.range (n+1), slope j t) t := by
    apply HasDerivAt.fun_sum
    intro j _
    have hp : 0 < (j : ℝ) + 1/2 := by positivity
    have h := ((hasDerivAt_id t).div_const ((j : ℝ) + 1/2)).arctan
    rw [show slope j t = (1 / (1 + (t / ((j : ℝ) + 1/2))^2)) *
        (1 / ((j : ℝ) + 1/2)) by
      unfold slope
      field_simp [hp.ne']]
    simpa only [id_eq] using h
  unfold phase
  simpa only [id_eq, one_mul] using left.fun_sub right

private lemma slope_nonneg (j : ℕ) (t : ℝ) : 0 ≤ slope j t := by
  unfold slope
  positivity

private lemma slope_le (j : ℕ) (t : ℝ) : slope j t ≤ 1 / ((j : ℝ) + 1/2) := by
  have hp : (0 : ℝ) < (j : ℝ) + 1/2 := by positivity
  unfold slope
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith only [sq_nonneg t]

private lemma le_slope {j : ℕ} (hj : 8192 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc 0 8192) :
    1 / ((j : ℝ) + 1/2 + 8192) ≤ slope j t := by
  have hp : (8192 : ℝ) ≤ (j : ℝ) + 1/2 := by
    have := (show (8192 : ℝ) ≤ j by exact_mod_cast hj)
    linarith
  have hs := mul_le_mul ht.2 ht.2 ht.1 (by norm_num : (0 : ℝ) ≤ 8192)
  unfold slope
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hs, hp]

private lemma log_step_upper {y : ℝ} (hy : 0 < y) :
    Real.log (y+1) - Real.log y ≤ 1/y := by
  rw [← Real.log_div (by positivity) hy.ne']
  simpa [add_div, div_self hy.ne', add_sub_cancel_left] using
    Real.log_le_sub_one_of_pos (show 0 < (y+1)/y by positivity)

private lemma log_step_lower {y : ℝ} (hy : 0 < y) :
    1/(y+1) ≤ Real.log (y+1) - Real.log y := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y/(y+1) by positivity)
  rw [Real.log_div hy.ne' (by positivity)] at h
  have he : y / (y+1) - 1 = -(1/(y+1)) := by field_simp; ring
  linarith

private lemma sum_slope_upper (n : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (n+1), slope j t) ≤
      2 + Real.log ((n : ℝ)+1/2) - Real.log (1/2) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add]
    linarith only [slope_le 0 t]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := slope_le (n+1) t
    have hlog := log_step_lower (show 0 < (n : ℝ)+1/2 by positivity)
    push_cast at h ⊢
    rw [show (n : ℝ)+1+1/2 = (n : ℝ)+1/2+1 by ring] at h ⊢
    linarith only [ih, h, hlog]

private lemma sum_slope_lower {n : ℕ} (hn : 8192 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc 0 8192) :
    Real.log ((n : ℝ)+8193+1/2) - Real.log (32769/2) ≤
      ∑ j ∈ Finset.range (n+1), slope j t := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ]
    have h := log_step_upper (show 0 < (32769/2 : ℝ) by norm_num)
    have h' := le_slope (j := 8192) (by decide) ht
    have hnon : 0 ≤ ∑ j ∈ Finset.range 8192, slope j t :=
      Finset.sum_nonneg fun j _ => slope_nonneg j t
    have hbase : (8192 : ℝ) + 8193 + 1/2 = 32769/2 + 1 := by norm_num
    have hr : (8192 : ℝ) + 1/2 + 8192 = 32769/2 := by norm_num
    norm_num only [Nat.cast_ofNat] at h' ⊢
    rw [hbase, hr] at *
    linarith only [h, h', hnon]
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have h := le_slope (j := n+1) (by omega) ht
    push_cast at h ⊢
    rw [show (n : ℝ) + 1 + 1/2 + 8192 = (n : ℝ) + 8193 + 1/2 by ring] at h
    have hlog := log_step_upper (show 0 < (n : ℝ)+8193+1/2 by positivity)
    rw [show (n : ℝ)+1+8193+1/2 = (n : ℝ)+8193+1/2+1 by ring]
    linarith only [ih, h, hlog]

private lemma phase_deriv_bound {n : ℕ} (hn : 8192 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc 0 8192) :
    ‖deriv (phase n) t‖ ≤ 16 := by
  rw [(phase_deriv n t).deriv, Real.norm_eq_abs, abs_le]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.log_div hn0.ne' Real.pi_ne_zero]
  have lp0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have lp2 : Real.log Real.pi ≤ 2 := by
    calc Real.log Real.pi ≤ Real.log (2^2) := Real.log_le_log Real.pi_pos (by nlinarith [Real.pi_lt_four])
      _ ≤ 2 := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hlow := sum_slope_lower hn ht
  have log_le := Real.log_le_log hn0 (show (n : ℝ) ≤ (n : ℝ)+8193+1/2 by linarith)
  have lbig : Real.log (32769/2) ≤ 15 := by
    calc Real.log (32769/2) ≤ Real.log (2^15) := Real.log_le_log (by norm_num) (by norm_num)
      _ ≤ 15 := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hu := sum_slope_upper n t
  have lhi := Real.log_le_log (show (0:ℝ)<(n:ℝ)+1/2 by positivity)
    (show (n:ℝ)+1/2 ≤ 2*(n:ℝ) by linarith)
  rw [Real.log_mul (by norm_num) hn0.ne'] at lhi
  have lhalf : Real.log (1/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [lhalf] at hu
  constructor <;> linarith [Real.log_two_lt_d9]

private lemma phase_difference {n : ℕ} (hn : 8192 ≤ n) {l r : ℝ} (hl : 0 ≤ l)
    (hlr : l < r) (hr : r ≤ 8192) (hd : r-l ≤ 1/16) :
    |phase n l - phase n r| ≤ 1 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := phase n) (a := l) (b := r) (C := 16)
    (fun x _ => (phase_deriv n x).hasDerivWithinAt)
    (fun x hx => by
      rw [← (phase_deriv n x).deriv]
      exact phase_deriv_bound hn ⟨hl.trans hx.1, hx.2.le.trans hr⟩)
    r ⟨hlr.le, le_rfl⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at h
  linarith


private def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi_apply (a : ZMod 4) : chi a = ((ZMod.χ₄ a : ℤ) : ℂ) := rfl

private lemma chi_odd : chi.Odd := by
  change chi (-1) = -1
  rw [chi_apply]
  have h : ZMod.χ₄ (-1) = -1 := by decide
  rw [h]
  norm_num

private lemma chi_ne_one : chi ≠ 1 := by
  intro h
  have ho : chi (-1) = -1 := chi_odd
  rw [h, MulChar.one_apply (isUnit_neg_one)] at ho
  norm_num at ho

private lemma chi_primitive : chi.IsPrimitive := by
  have hd := chi.conductor_dvd_level
  have hc : chi.conductor = 1 ∨ chi.conductor = 2 ∨ chi.conductor = 4 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
    generalize chi.conductor = n at hd hb ⊢
    interval_cases n <;> norm_num at *
  rcases hc with h | h | h
  · exact (chi_ne_one ((eq_one_iff_conductor_eq_one).mpr h)).elim
  · obtain ⟨hdiv, ψ, he⟩ := h ▸ chi.factorsThrough_conductor
    have hv : chi (-1) = 1 := by
      rw [he]
      have heval := changeLevel_eq_cast_of_dvd' ψ hdiv
        (show IsCoprime (-1 : ℤ) (4 : ℤ) by exact IsCoprime.neg_left (isCoprime_one_left))
      simpa only [Int.cast_neg, Int.cast_one, show (-1 : ZMod 2) = 1 by decide, map_one] using heval
    have ho : chi (-1) = -1 := chi_odd
    rw [hv] at ho
    norm_num at ho
  · exact h

private lemma chi_inv : chi⁻¹ = chi := by
  ext a
  rw [MulChar.inv_apply_eq_inv' chi (a : ZMod 4)]
  have hr := chi_apply (a : ZMod 4)
  have h : ZMod.χ₄ (a : ZMod 4) = -1 ∨ ZMod.χ₄ (a : ZMod 4) = 0 ∨ ZMod.χ₄ (a : ZMod 4) = 1 := by
    have ht : ∀ b : ZMod 4, ZMod.χ₄ b = -1 ∨ ZMod.χ₄ b = 0 ∨ ZMod.χ₄ b = 1 := by decide
    exact ht a
  rcases h with h | h | h <;> rw [hr, h] <;> norm_num

private lemma chi_L_conj (s : ℂ) : LFunction chi (conj s) = conj (LFunction chi s) := by
  have hf : Differentiable ℂ (LFunction chi) := differentiable_LFunction chi_ne_one
  have hg : Differentiable ℂ (fun z ↦ conj (LFunction chi (conj z))) := fun _ =>
    differentiableAt_conj_conj_iff.mpr (hf _)
  have hsum (s : ℂ) (hs : 1 < s.re) : conj (LFunction chi (conj s)) = LFunction chi s := by
    rw [LFunction_eq_LSeries _ (by simpa only [conj_re] using hs),
      LFunction_eq_LSeries _ hs, LSeries, LSeries, conj_tsum]
    apply tsum_congr
    intro n
    rw [LSeries.term_def, LSeries.term_def]
    split
    · simp
    · rw [map_div₀]
      have hpow := conj_cpow (n : ℂ) s (by rw [natCast_arg]; positivity)
      rw [conj_natCast] at hpow
      rw [← hpow, chi_apply, map_intCast]
  have hfg : EqOn (fun z ↦ conj (LFunction chi (conj z))) (LFunction chi) univ :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hf.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ))
      (eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)) hsum)
  simpa using congrArg (starRingEnd ℂ) (hfg (mem_univ s))

private noncomputable def product (s : ℂ) : ℂ := riemannZeta s * LFunction chi s

private noncomputable def gamma (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (-s) * Gamma s

private lemma pow_conj {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    (a : ℂ) ^ (conj s) = conj ((a : ℂ) ^ s) := by
  simpa only [conj_ofReal, conj_conj] using conj_cpow (a : ℂ) (conj s)
    (by rw [arg_ofReal_of_nonneg ha]; positivity)

private lemma gamma_conj (s : ℂ) : gamma (conj s) = conj (gamma s) := by
  simp only [gamma, Gamma_conj, map_mul]
  rw [← map_neg, pow_conj Real.pi_pos.le]

private noncomputable def completion (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * completedRiemannZeta s * completedLFunction chi s

private lemma gamma_ne_zero {s : ℂ} (hs : 0 < s.re) : gamma s ≠ 0 := by
  unfold gamma
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (Gamma_ne_zero_of_re_pos hs)

private lemma complete_eq {s : ℂ} (hs : 0 < s.re) :
    completion s = 2 * gamma s * product s := by
  have hsz : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : 0 < (s+1).re := by simp; linarith
  have hz : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hsz]
    field_simp [Gammaℝ_ne_zero_of_re_pos hs]
  have hl : completedLFunction chi s = Gammaℝ (s + 1) * LFunction chi s := by
    rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hsz), chi_odd.gammaFactor_def]
    field_simp [Gammaℝ_ne_zero_of_re_pos hs1]
  unfold completion gamma product
  rw [hz, hl]
  calc (2 : ℂ) ^ s * (Gammaℝ s * riemannZeta s) * (Gammaℝ (s + 1) * LFunction chi s)
      = (2 : ℂ) ^ s * (Gammaℝ s * Gammaℝ (s + 1)) * (riemannZeta s * LFunction chi s) := by ring
    _ = _ := by
      rw [Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def]
      have hpower : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
        rw [ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le]
        norm_cast
      rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; norm_num,
        hpower, cpow_neg (2 : ℂ) s]
      have htwo : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
      field_simp

private lemma log_four : Complex.log (4 : ℂ) = 2 * Complex.log 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num : (0 : ℝ) ≤ 4),
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
    h4, Real.log_pow]
  push_cast
  norm_num

private lemma complete_flip (s : ℂ) : completion (1-s) = rootNumber chi * completion s := by
  unfold completion
  rw [completedRiemannZeta_one_sub, chi_primitive.completedLFunction_one_sub, chi_inv]
  have hpow : (2 : ℂ) ^ (1 - s) * (4 : ℂ) ^ (s - 1/2) = (2 : ℂ) ^ s := by
    rw [cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
      cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← exp_add, log_four]
    congr 1
    ring
  push_cast
  calc (2 : ℂ) ^ (1-s) * completedRiemannZeta s *
        ((4 : ℂ) ^ (s-1/2) * rootNumber chi * completedLFunction chi s)
      = ((2 : ℂ) ^ (1-s) * (4 : ℂ) ^ (s-1/2)) *
        (rootNumber chi * (completedRiemannZeta s * completedLFunction chi s)) := by ring
    _ = _ := by rw [hpow]; ring

private lemma complete_line (t : ℝ) :
    conj (completion (z t)) = rootNumber chi * completion (z t) := by
  have hz : 0 < (z t).re := by norm_num [z]
  have hf : conj (z t) = 1 - z t := by
    apply Complex.ext <;> norm_num [z, sub_re, sub_im, conj_re, conj_im]
  have h := complete_flip (z t)
  rw [← hf] at h
  rw [← h, complete_eq (s := z t) hz,
    complete_eq (s := conj (z t)) (by simpa only [conj_re] using hz)]
  simp only [product, map_mul, gamma_conj, riemannZeta_conj, chi_L_conj, map_ofNat]


private noncomputable def cis (u : ℝ) : ℂ := exp ((u : ℂ) * I)

private lemma cis_add (u v : ℝ) : cis (u+v) = cis u * cis v := by
  simp only [cis, ofReal_add, add_mul, exp_add]

private lemma cis_sub (u v : ℝ) : cis (u-v) = cis u / cis v := by
  simp only [cis, ofReal_sub, sub_mul, exp_sub]

private lemma cis_conj (u : ℝ) : conj (cis u) = cis (-u) := by
  rw [cis, ← exp_conj]
  simp [cis, mul_neg, neg_mul]

private lemma cis_ne (u : ℝ) : cis u ≠ 0 := exp_ne_zero _

private lemma cis_re (u : ℝ) : (cis u).re = Real.cos u := by
  unfold cis
  rw [exp_re]
  simp [mul_re, mul_im]

private lemma cis_norm (u : ℝ) : ‖cis u‖ = 1 := norm_exp_ofReal_mul_I _

private lemma cis_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    cis (∑ j ∈ s, f j) = ∏ j ∈ s, cis (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cis]
  | insert a s h ih => simp [h, cis_add, ih]

private lemma right_half_plane_polar {s : ℂ} (hs : 0 < s.re) :
    s = (‖s‖ : ℂ) * cis (Real.arctan (s.im / s.re)) := by
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]
  exact (norm_mul_exp_arg_mul_I s).symm

private lemma real_pow_cis {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (a : ℂ) ^ z t = (Real.exp (Real.log a / 2) : ℂ) * cis (t * Real.log a) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'), ← ofReal_log ha.le]
  unfold cis
  rw [ofReal_exp, ← exp_add]
  congr 1
  have hz : z t = (1/2 : ℂ) + (t : ℂ) * I := by
    apply Complex.ext <;> norm_num [z, mul_re, mul_im]
  rw [hz]
  push_cast
  ring

private lemma scaled_pow {n : ℕ} (hn : 0 < n) (s : ℂ) :
    (Real.pi : ℂ) ^ (-s) * (n : ℂ) ^ s = (((n : ℝ)/Real.pi : ℝ) : ℂ) ^ s := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : (0 : ℝ) < (n : ℝ) / Real.pi := by positivity
  rw [cpow_def_of_ne_zero hp, cpow_def_of_ne_zero hc,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hq.ne'), ← exp_add]
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_log hn'.le, ← ofReal_log Real.pi_pos.le, ← ofReal_log hq.le,
    Real.log_div hn'.ne' Real.pi_ne_zero, ofReal_sub]
  congr 1
  ring

private noncomputable def approximation (n : ℕ) (t : ℝ) : ℂ :=
  (Real.pi : ℂ) ^ (-z t) * GammaSeq (z t) n

private lemma approximation_tends (t : ℝ) :
    Tendsto (fun n : ℕ => approximation n t) atTop (𝓝 (gamma (z t))) :=
  tendsto_const_nhds.mul (GammaSeq_tendsto_Gamma (z t))

private lemma approximation_polar {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∃ a : ℝ, 0 < a ∧ approximation n t = (a : ℂ) * cis (phase n t) := by
  let u (j : ℕ) := z t + (j : ℂ)
  let v (j : ℕ) := Real.arctan (t / ((j : ℝ) + 1/2))
  have hre (j : ℕ) : 0 < (u j).re := by simp [u, z]; positivity
  have nz (j : ℕ) : u j ≠ 0 := by intro h; have := hre j; simp [h] at this
  have hv (j : ℕ) : u j = (‖u j‖ : ℂ) * cis (v j) := by
    convert right_half_plane_polar (hre j) using 3
    simp [u, v, z, add_comm]
  have hden : (∏ j ∈ Finset.range (n+1), u j) =
      (((∏ j ∈ Finset.range (n+1), ‖u j‖) : ℝ) : ℂ) *
        cis (∑ j ∈ Finset.range (n+1), v j) := by
    rw [ofReal_prod, cis_finset_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => hv j)
  have denpos : 0 < ∏ j ∈ Finset.range (n+1), ‖u j‖ :=
    Finset.prod_pos (fun j _ => norm_pos_iff.mpr (nz j))
  let a : ℝ := Real.exp (Real.log ((n : ℝ)/Real.pi)/2) * n.factorial /
    (∏ j ∈ Finset.range (n+1), ‖u j‖)
  refine ⟨a, by unfold a; positivity, ?_⟩
  unfold approximation GammaSeq
  rw [show (∏ j ∈ Finset.range (n + 1), (z t + (j : ℂ))) = _ from hden,
    ← mul_div_assoc, ← mul_assoc, scaled_pow hn, real_pow_cis (by positivity) t]
  rw [phase, cis_sub]
  dsimp [a, v]
  push_cast
  have hden0 : (((∏ j ∈ Finset.range (n+1), ‖u j‖) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr denpos.ne'
  field_simp [hden0, cis_ne]
  ring

private lemma angular_lower (l r : ℝ) {n : ℕ} (hn : 0 < n)
    (hphase : |phase n l - phase n r| ≤ 1) :
    Real.cos 1 * ‖approximation n l * conj (approximation n r)‖ ≤
      (approximation n l * conj (approximation n r)).re := by
  obtain ⟨a, ha, hl⟩ := approximation_polar hn l
  obtain ⟨b, hb, hr⟩ := approximation_polar hn r
  rw [hl, hr, map_mul, conj_ofReal, cis_conj,
    show (a : ℂ) * cis (phase n l) * ((b : ℂ) * cis (-phase n r)) =
      ((a*b : ℝ) : ℂ) * cis (phase n l - phase n r) by
        rw [sub_eq_add_neg, cis_add, ofReal_mul]; ring]
  rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos ha hb), re_ofReal_mul, cis_re]
  rw [mul_comm (Real.cos 1)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos ha hb).le
  rw [← Real.cos_abs (phase n l - phase n r)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) hphase


/-- Euler's approximations stay in an acute angle for the two endpoints.
The angular bound is uniform, so it survives passage to the Gamma limit. -/
private lemma gamma_angular {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 8192)
    (hd : r-l ≤ 1/16) : 0 < (gamma (z l) * conj (gamma (z r))).re := by
  let G := gamma (z l) * conj (gamma (z r))
  have nz : G ≠ 0 := by
    apply mul_ne_zero (gamma_ne_zero (by norm_num [z]))
    simpa using (gamma_ne_zero (s := z r) (by norm_num [z]))
  have ht : Tendsto (fun n => approximation n l * conj (approximation n r)) atTop (𝓝 G) :=
    (approximation_tends l).mul (continuous_conj.continuousAt.tendsto.comp (approximation_tends r))
  have h := le_of_tendsto_of_tendsto
    ((continuous_norm.continuousAt.tendsto.comp ht).const_mul (Real.cos 1))
    (continuous_re.continuousAt.tendsto.comp ht) (by
      filter_upwards [eventually_ge_atTop (8192 : ℕ)] with n hn
      exact angular_lower l r (by omega) (phase_difference hn hl hlr hr hd))
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  exact (mul_pos hc (norm_pos_iff.mpr nz)).trans_le h

private lemma reference_is_real (l t : ℝ) :
    conj (completion (z l) * conj (completion (z t))) =
      completion (z l) * conj (completion (z t)) := by
  rw [map_mul, conj_conj, complete_line l, complete_line t]
  ring

private lemma completion_continuous_on_line : Continuous (fun t : ℝ => completion (z t)) := by
  have hz : Continuous z := by
    have he : z = fun t : ℝ => (1/2 : ℂ) + (t : ℂ) * I := by
      funext t
      apply Complex.ext <;> simp [z, mul_re, mul_im]
    rw [he]
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have hne0 : z t ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [z] at this
  have hne1 : z t ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [z] at this
  have hpow : Continuous (fun s : ℂ => (2 : ℂ) ^ s) := by fun_prop
  exact ((hpow.continuousAt.mul (differentiableAt_completedZeta hne0 hne1).continuousAt).mul
    (differentiableAt_completedLFunction chi (z t) (.inl hne0) (.inl hne1)).continuousAt).comp hz.continuousAt

private theorem short_interval_zero (l r : ℝ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 8192)
    (hd : r-l ≤ 1/16) (hneg : (product (z l) * conj (product (z r))).re < 0) :
    ∃ t ∈ Set.Ioo l r, product (z t) = 0 := by
  let F (t : ℝ) := (completion (z l) * conj (completion (z t))).re
  let W := product (z l) * conj (product (z r))
  let G := gamma (z l) * conj (gamma (z r))
  have hg : 0 < G.re := gamma_angular hl hlr hr hd
  have Gnz : G ≠ 0 := by intro he; simp [he] at hg
  have hreal (t : ℝ) : (F t : ℂ) = completion (z l) * conj (completion (z t)) :=
    Complex.conj_eq_iff_re.mp (reference_is_real l t)
  have he : (F r : ℂ) = 4 * (G * W) := by
    rw [hreal, complete_eq (s := z l) (by norm_num [z]),
      complete_eq (s := z r) (by norm_num [z])]
    simp only [map_mul, map_ofNat]
    unfold G W
    ring
  have key : W * (G * conj G) = ((F r / 4 : ℝ) : ℂ) * conj G := by
    rw [ofReal_div, he]
    push_cast
    ring
  have hk := congrArg Complex.re key
  rw [Complex.mul_conj] at hk
  simp only [mul_re, ofReal_re, ofReal_im, conj_re, mul_zero, zero_mul, sub_zero] at hk
  have hFr : F r < 0 := by
    have hw : W.re < 0 := hneg
    have np := Complex.normSq_pos.mpr Gnz
    have hn : W.re * normSq G < 0 := mul_neg_of_neg_of_pos hw np
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (by positivity : 0 ≤ F r / 4) hg.le)) (hk ▸ hn)
  have hPl : product (z l) ≠ 0 := by
    intro he; simp [he] at hneg
  have hFl : 0 < F l := by
    unfold F
    rw [Complex.mul_conj, ofReal_re]
    apply Complex.normSq_pos.mpr
    rw [complete_eq (by norm_num [z])]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (gamma_ne_zero (by norm_num [z]))) hPl
  have cont : Continuous F :=
    continuous_re.comp (continuous_const.mul (continuous_conj.comp completion_continuous_on_line))
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' hlr.le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F r) (F l) from ⟨hFr.le, hFl.le⟩)
  have htopen : t ∈ Set.Ioo l r := by
    constructor
    · rcases ht.1.eq_or_lt with h | h
      · subst t; rw [hzero] at hFl; exact (lt_irrefl 0 hFl).elim
      · exact h
    · rcases ht.2.eq_or_lt with h | h
      · subst t; rw [hzero] at hFr; exact (lt_irrefl 0 hFr).elim
      · exact h
  have hzeroC := hreal t
  rw [hzero, ofReal_zero] at hzeroC
  have gnz := gamma_ne_zero (s := z t) (by norm_num [z])
  have flz : completion (z l) ≠ 0 := by
    rw [complete_eq (by norm_num [z])]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (gamma_ne_zero (by norm_num [z]))) hPl
  have hct : conj (completion (z t)) = 0 := (mul_eq_zero.mp hzeroC.symm).resolve_left flz
  have htz : completion (z t) = 0 := by simpa using congrArg (starRingEnd ℂ) hct
  rw [complete_eq (by norm_num [z])] at htz
  exact ⟨t, htopen, (mul_eq_zero.mp htz).resolve_left (mul_ne_zero (by norm_num) gnz)⟩

end A263979Certificate

theorem OMA.solution : OMA.R_oeis_a263979_R2_H2_R1_H2_R2_H1_R1.H2 :=
  A263979Certificate.short_interval_zero
