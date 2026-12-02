import Mathlib

/-!
# Formal Verification of Derivations in *From Total WAR to WAR Rate*

This file formalizes and verifies every mathematical proposition, identity,
and inequality in `zwar_paper.tex` against Mathlib (`v4.26.0`), with zero
`sorry`s and only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open scoped Real BigOperators MeasureTheory ProbabilityTheory Topology NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Set Finset

noncomputable section

namespace ZwarProofs

/-! ## Section 0: Core Definitions -/

/-- The one-parameter α-family `Z_α = W / N^α`. -/
def Z_alpha (W N α : ℝ) : ℝ := W / N ^ α

/-- Generalized score against a null rate `r₀`: `Z_{α,r₀} = (W - r₀ N) / N^α`. -/
def Z_null (W N r₀ α : ℝ) : ℝ := (W - r₀ * N) / N ^ α

/-- Exponent `γ = 1 / (1 - α)` linking season-value convexity and two-way combination. -/
def gamma (α : ℝ) : ℝ := 1 / (1 - α)

/-- Signed power `sgn(x) * |x|^p`. -/
def signedPow (x p : ℝ) : ℝ := Real.sign x * |x| ^ p

/-- Two-coordinate inner sum `I_α = ∑_k sgn(W_k) |W_k|^γ / N_k^(γ - 1)`. -/
def I_twoway (W_pos PA W_pitch BF α : ℝ) : ℝ :=
  signedPow W_pos (gamma α) / PA ^ (gamma α - 1) +
  signedPow W_pitch (gamma α) / BF ^ (gamma α - 1)

/-- Value-consistent two-coordinate score `Z_{α,2D} = sgn(I_α) |I_α|^(1/γ)` (Definition 1). -/
def Z_twoway (W_pos PA W_pitch BF α : ℝ) : ℝ :=
  signedPow (I_twoway W_pos PA W_pitch BF α) (1 / gamma α)

/-- Pooled-exposure score `(W_pos + W_pitch) / (PA + BF)^α`. -/
def Z_pool (W_pos PA W_pitch BF α : ℝ) : ℝ :=
  (W_pos + W_pitch) / (PA + BF) ^ α

lemma gamma_pos {α : ℝ} (hα : α < 1) : 0 < gamma α := by
  unfold gamma
  have : 0 < 1 - α := sub_pos.mpr hα
  positivity

lemma one_le_gamma {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : 1 ≤ gamma α := by
  unfold gamma
  rw [one_le_div (sub_pos.mpr h1)]
  linarith

lemma one_lt_gamma {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 1 < gamma α := by
  unfold gamma
  rw [one_lt_div (sub_pos.mpr h1)]
  linarith

lemma one_div_gamma {α : ℝ} : 1 / gamma α = 1 - α := by
  unfold gamma
  rw [one_div_one_div]

lemma alpha_mul_gamma {α : ℝ} (h1 : α ≠ 1) : α * gamma α = gamma α - 1 := by
  unfold gamma
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hsub]
  ring

lemma gamma_sub_one_div_gamma {α : ℝ} (h1 : α ≠ 1) : (gamma α - 1) / gamma α = α := by
  unfold gamma
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hsub]
  ring

lemma signedPow_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : signedPow x p = x ^ p := by
  unfold signedPow
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.sign_zero, Real.zero_rpow hp.ne']
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]

lemma signedPow_neg {x p : ℝ} (hx : x < 0) : signedPow x p = -((-x) ^ p) := by
  unfold signedPow
  rw [Real.sign_of_neg hx, abs_of_neg hx]
  ring

lemma signedPow_zero_left {p : ℝ} (hp : 0 < p) : signedPow 0 p = 0 := by
  unfold signedPow
  simp [Real.sign_zero, Real.zero_rpow hp.ne']

private lemma real_sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

lemma signedPow_one_right (x : ℝ) : signedPow x 1 = x := by
  unfold signedPow
  rw [Real.rpow_one, real_sign_mul_abs]

/-! ## Section 1: Eq. (4) Endpoints and Weighted Geometric Mean -/

theorem z_alpha_zero (W N : ℝ) : Z_alpha W N 0 = W := by
  simp [Z_alpha]

theorem z_alpha_one (W N : ℝ) : Z_alpha W N 1 = W / N := by
  simp [Z_alpha]

/-- Appendix F (`app:units`): with the floor `max 0 1 = 1`, a zero-exposure player scores `W`. -/
theorem z_alpha_zero_exposure (W α : ℝ) : Z_alpha W (max 0 1) α = W := by
  unfold Z_alpha
  norm_num

/-- Section 6.1 (`sec:hitters`): scaling `(W, N)` by `c > 0` scales `Z_α` by `c^(1 - α)`. -/
theorem z_alpha_homogeneous_scaling {c W N α : ℝ} (hc : 0 < c) (hN : 0 < N) :
    Z_alpha (c * W) (c * N) α = c ^ (1 - α) * Z_alpha W N α := by
  unfold Z_alpha
  rw [Real.mul_rpow hc.le hN.le, Real.rpow_sub hc, Real.rpow_one]
  have hcα : c ^ α ≠ 0 := (Real.rpow_pos_of_pos hc α).ne'
  have hNα : N ^ α ≠ 0 := (Real.rpow_pos_of_pos hN α).ne'
  field_simp [hcα, hNα]

/-- Section 6.1 (`sec:hitters`): pairwise crossover exponent between shorter (`N₁`) and longer (`N₂`)
positive careers (`Z_α(W₁, N₁) > Z_α(W₂, N₂)` iff `α > log(W₂/W₁) / log(N₂/N₁)`). -/
theorem z_alpha_crossover_iff {W₁ N₁ W₂ N₂ α : ℝ}
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hN₁ : 0 < N₁) (hNlt : N₁ < N₂) :
    Z_alpha W₁ N₁ α > Z_alpha W₂ N₂ α ↔
      α > Real.log (W₂ / W₁) / Real.log (N₂ / N₁) := by
  have hN₂ : 0 < N₂ := hN₁.trans hNlt
  have hZ₁ : 0 < Z_alpha W₁ N₁ α := by unfold Z_alpha; positivity
  have hZ₂ : 0 < Z_alpha W₂ N₂ α := by unfold Z_alpha; positivity
  have hlogN : 0 < Real.log (N₂ / N₁) := Real.log_pos ((one_lt_div hN₁).mpr hNlt)
  rw [gt_iff_lt, gt_iff_lt, ← Real.log_lt_log_iff hZ₂ hZ₁]
  unfold Z_alpha
  rw [Real.log_div hW₂.ne' (Real.rpow_pos_of_pos hN₂ _).ne',
      Real.log_div hW₁.ne' (Real.rpow_pos_of_pos hN₁ _).ne',
      Real.log_rpow hN₂, Real.log_rpow hN₁,
      Real.log_div hW₂.ne' hW₁.ne',
      div_lt_iff₀ hlogN, Real.log_div hN₂.ne' hN₁.ne']
  constructor <;> intro h <;> linarith

theorem z_alpha_weighted_geom_mean {W N α : ℝ} (hW : 0 ≤ W) (hN : 0 < N) :
    Z_alpha W N α = W ^ (1 - α) * (W / N) ^ α := by
  unfold Z_alpha
  rw [Real.div_rpow hW hN.le]
  have h1 : W ^ (1 - α) * W ^ α = W := by
    rcases eq_or_lt_of_le hW with rfl | hWpos
    · by_cases hα : α = 0
      · subst hα; simp
      · by_cases h1 : 1 - α = 0
        · have : α = 1 := by linarith
          subst this; simp
        · simp [Real.zero_rpow h1, Real.zero_rpow hα]
    · rw [← Real.rpow_add hWpos]
      simp
  calc W / N ^ α
      = (W ^ (1 - α) * W ^ α) / N ^ α := by rw [h1]
    _ = W ^ (1 - α) * (W ^ α / N ^ α) := by ring

theorem abs_z_alpha_weighted_geom_mean {W N α : ℝ} (hN : 0 < N) :
    |Z_alpha W N α| = |W| ^ (1 - α) * |W / N| ^ α := by
  unfold Z_alpha
  have hNα : 0 < N ^ α := Real.rpow_pos_of_pos hN α
  rw [abs_div, abs_of_pos hNα, abs_div, abs_of_pos hN]
  exact z_alpha_weighted_geom_mean (abs_nonneg W) hN

theorem abs_z_half_geom_mean {W N : ℝ} (hN : 0 < N) :
    |Z_alpha W N (1 / 2)| = Real.sqrt (|W| * |W / N|) := by
  rw [abs_z_alpha_weighted_geom_mean hN]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← Real.mul_rpow (abs_nonneg W) (abs_nonneg (W / N)), Real.sqrt_eq_rpow]

/-! ## Section 2: Proposition 1 (`prop:alpha`, Marginal-Rate Threshold) -/

private lemma prop_alpha_hasDerivWithinAt_aux {W : ℝ → ℝ} {r_marg N α : ℝ} {s : Set ℝ}
    (hW : HasDerivWithinAt W r_marg s N) (hN : 0 < N) :
    HasDerivWithinAt (fun n => Z_alpha (W n) n α)
      (N ^ (-α) * (r_marg - α * (W N / N))) s N := by
  unfold Z_alpha
  have hpow : HasDerivAt (fun n : ℝ => n ^ α) (α * N ^ (α - 1)) N := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl hN.ne')
  have hdiv := hW.div hpow.hasDerivWithinAt (Real.rpow_pos_of_pos hN α).ne'
  convert hdiv using 1
  have hNne : N ≠ 0 := hN.ne'
  have hp1 : N ^ α ≠ 0 := (Real.rpow_pos_of_pos hN α).ne'
  have hpow_sub : N ^ (α - 1) = N ^ α / N := by
    rw [Real.rpow_sub hN, Real.rpow_one]
  have hpow_neg : N ^ (-α) = (N ^ α)⁻¹ := Real.rpow_neg hN.le α
  rw [hpow_sub, hpow_neg]
  field_simp [hNne, hp1]

theorem prop_alpha_hasDerivAt {W : ℝ → ℝ} {r_marg N α : ℝ}
    (hW : HasDerivAt W r_marg N) (hN : 0 < N) :
    HasDerivAt (fun n => Z_alpha (W n) n α)
      (N ^ (-α) * (r_marg - α * (W N / N))) N := by
  rw [← hasDerivWithinAt_univ]
  exact prop_alpha_hasDerivWithinAt_aux hW.hasDerivWithinAt hN

theorem prop_alpha_continuous_iff {W N r_marg α : ℝ} (hN : 0 < N) :
    N ^ (-α) * (r_marg - α * (W / N)) > 0 ↔ r_marg > α * (W / N) := by
  have hpos : 0 < N ^ (-α) := Real.rpow_pos_of_pos hN (-α)
  rw [gt_iff_lt, mul_pos_iff_of_pos_left hpos, sub_pos, gt_iff_lt]

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): direct derivative equivalence combining
`prop_alpha_hasDerivAt` and `prop_alpha_continuous_iff`. -/
theorem prop_alpha_deriv_pos_iff {W : ℝ → ℝ} {r_marg N α : ℝ}
    (hW : HasDerivAt W r_marg N) (hN : 0 < N) :
    deriv (fun x => Z_alpha (W x) x α) N > 0 ↔ r_marg > α * (W N / N) := by
  rw [(prop_alpha_hasDerivAt hW hN).deriv]
  exact prop_alpha_continuous_iff hN

theorem prop_alpha_continuous_lt_iff {W N r_marg α : ℝ} (hN : 0 < N) :
    N ^ (-α) * (r_marg - α * (W / N)) < 0 ↔ r_marg < α * (W / N) := by
  have hpos : 0 < N ^ (-α) := Real.rpow_pos_of_pos hN (-α)
  constructor
  · intro h
    by_contra hge
    have hnn : 0 ≤ N ^ (-α) * (r_marg - α * (W / N)) :=
      mul_nonneg hpos.le (sub_nonneg.mpr (le_of_not_gt hge))
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)

theorem prop_alpha_discrete_iff {W N ΔW ΔN α : ℝ}
    (hN : 0 < N) (hΔN : 0 < ΔN) :
    Z_alpha (W + ΔW) (N + ΔN) α > Z_alpha W N α ↔
      ΔW / ΔN > (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) := by
  unfold Z_alpha
  have hN_add : 0 < N + ΔN := by linarith
  have hpowN : 0 < N ^ α := Real.rpow_pos_of_pos hN α
  have hpowN_add : 0 < (N + ΔN) ^ α := Real.rpow_pos_of_pos hN_add α
  have hratio : (N + ΔN) / N = 1 + ΔN / N := by field_simp [hN.ne']
  have hpow_ratio : (N + ΔN) ^ α / N ^ α = (1 + ΔN / N) ^ α := by
    rw [← Real.div_rpow hN_add.le hN.le, hratio]
  have hrhs :
      (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) =
        (((N + ΔN) ^ α / N ^ α - 1) * W) / ΔN := by
    rw [hpow_ratio]
    field_simp [hN.ne', hΔN.ne']
  rw [hrhs, gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ hpowN hpowN_add]
  rw [div_lt_div_iff₀ hΔN hΔN]
  have hmul :
      W * (N + ΔN) ^ α < (W + ΔW) * N ^ α ↔
        ((N + ΔN) ^ α / N ^ α - 1) * W < ΔW := by
    calc W * (N + ΔN) ^ α < (W + ΔW) * N ^ α
        ↔ (W * (N + ΔN) ^ α) / N ^ α < ((W + ΔW) * N ^ α) / N ^ α :=
          (div_lt_div_iff_of_pos_right hpowN).symm
      _ ↔ ((N + ΔN) ^ α / N ^ α) * W < W + ΔW := by
          field_simp [hpowN.ne']
      _ ↔ ((N + ΔN) ^ α / N ^ α - 1) * W < ΔW := by
          constructor <;> intro h <;> linarith
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul.trans (mul_lt_mul_iff_left₀ hΔN).symm

theorem prop_alpha_discrete_le_continuous {α x : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 < x) :
    ((1 + x) ^ α - 1) / x ≤ α := by
  let f : ℝ → ℝ := fun t => (1 + t) ^ α
  let f' : ℝ → ℝ := fun t => α * (1 + t) ^ (α - 1)
  have hf_cont : ContinuousOn f (Icc 0 x) := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos.ne')).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt f (f' t) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hd := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    simpa [f, f'] using hd.rpow_const (Or.inl hpos.ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx hf_cont hf_deriv
  have h1 : f 0 = 1 := by simp [f]
  have h2 : f x = (1 + x) ^ α := rfl
  rw [h2, h1, sub_zero] at hslope
  rw [← hslope]
  have hcpos : 1 ≤ 1 + c := by linarith [hc.1]
  have hpow_le : (1 + c) ^ (α - 1) ≤ 1 := by
    have hle : α - 1 ≤ 0 := by linarith
    simpa using Real.rpow_le_rpow_of_exponent_le hcpos hle
  calc f' c = α * (1 + c) ^ (α - 1) := rfl
    _ ≤ α * 1 := mul_le_mul_of_nonneg_left hpow_le hα0
    _ = α := mul_one α

private lemma mvt_abs_bound {f f' : ℝ → ℝ} {K : ℝ} {k : ℕ}
    (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hderiv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |f' t| ≤ K * |t| ^ k)
    {x : ℝ} (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    |f x| ≤ K * |x| ^ (k + 1) := by
  have hf_cont : ∀ a b, a ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) → b ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) →
      ContinuousOn f (Icc a b) := by
    intro a b ha hb t ht
    have ht' : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨by linarith [ha.1, ht.1], by linarith [hb.2, ht.2]⟩
    exact (hderiv t ht').continuousAt.continuousWithinAt
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hderiv' : ∀ t ∈ Ioo x 0, HasDerivAt f (f' t) t := fun t ht =>
      hderiv t ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hneg (hf_cont x 0 hx h0) hderiv'
    have hcmem : c ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨by linarith [hx.1, hc.1], by linarith [hc.2]⟩
    have hfx : f x = f' c * x := by
      rw [hslope, hf0]; field_simp [hneg.ne]; ring
    have hcle : |c| ≤ |x| := by
      rw [abs_of_neg hc.2, abs_of_neg hneg]; linarith [hc.1]
    calc |f x| = |f' c| * |x| := by rw [hfx, abs_mul]
      _ ≤ (K * |c| ^ k) * |x| := mul_le_mul_of_nonneg_right (hbound c hcmem) (abs_nonneg x)
      _ ≤ (K * |x| ^ k) * |x| := by gcongr
      _ = K * |x| ^ (k + 1) := by rw [pow_succ]; ring
  · simp [hf0]
  · have hderiv' : ∀ t ∈ Ioo 0 x, HasDerivAt f (f' t) t := fun t ht =>
      hderiv t ⟨by linarith [ht.1], by linarith [hx.2, ht.2]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hpos (hf_cont 0 x h0 hx) hderiv'
    have hcmem : c ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨by linarith [hc.1], by linarith [hx.2, hc.2]⟩
    have hfx : f x = f' c * x := by
      rw [hslope, hf0, sub_zero, sub_zero, div_mul_cancel₀ _ hpos.ne']
    have hcle : |c| ≤ |x| := by
      rw [abs_of_pos hc.1, abs_of_pos hpos]; exact hc.2.le
    calc |f x| = |f' c| * |x| := by rw [hfx, abs_mul]
      _ ≤ (K * |c| ^ k) * |x| := mul_le_mul_of_nonneg_right (hbound c hcmem) (abs_nonneg x)
      _ ≤ (K * |x| ^ k) * |x| := by gcongr
      _ = K * |x| ^ (k + 1) := by rw [pow_succ]; ring

/-- Second-order Taylor expansion of the discrete threshold factor `(1+x)^α`:
`((1 + x)^α - 1)/x - (α - α*(1-α)/2 * x) = O(x^2)` as `x → 0`, `x ≠ 0`. -/
theorem prop_alpha_taylor_isBigO (α : ℝ) :
    (fun x : ℝ => ((1 + x) ^ α - 1) / x - (α - α * (1 - α) / 2 * x))
      =O[𝓝[≠] (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
  let R : ℝ → ℝ := fun x => (1 + x) ^ α - (1 + α * x + α * (α - 1) / 2 * x ^ 2)
  let R' : ℝ → ℝ := fun x => α * (1 + x) ^ (α - 1) - (α + α * (α - 1) * x)
  let R'' : ℝ → ℝ := fun x => α * (α - 1) * ((1 + x) ^ (α - 2) - 1)
  let h : ℝ → ℝ := fun x => (1 + x) ^ (α - 2) - 1
  let h' : ℝ → ℝ := fun x => (α - 2) * (1 + x) ^ (α - 3)
  have hh'_cont : ContinuousOn (fun t => |h' t|) (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    refine continuous_abs.comp_continuousOn ?_
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    exact (continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos.ne'))).continuousWithinAt
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num, by norm_num⟩ hh'_cont
  let M : ℝ := |h' t_max|
  have hM : 0 ≤ M := abs_nonneg _
  have hh_deriv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt h (h' t) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hd := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const (p := α - 2) (Or.inl hpos.ne')
    convert hd.sub (hasDerivAt_const t (1 : ℝ)) using 1
    simp only [h', zero_add, one_mul, sub_zero]
    rw [show (α - 2) - 1 = α - 3 by ring]
    rfl
  have hh_bound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |h t| ≤ M * |t| ^ (0 + 1) :=
    fun t ht => mvt_abs_bound hM (by simp [h]) hh_deriv
      (fun u hu => by simpa using ht_max hu) ht
  let C : ℝ := |α * (α - 1)| * M
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) hM
  have hR''_bound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |R'' t| ≤ C * |t| ^ 1 := by
    intro t ht
    calc |R'' t| = |α * (α - 1)| * |h t| := by simp [R'', h, abs_mul]
      _ ≤ |α * (α - 1)| * (M * |t| ^ (0 + 1)) := mul_le_mul_of_nonneg_left (hh_bound t ht) (abs_nonneg _)
      _ = C * |t| ^ 1 := by simp [C]; ring
  have hR'_deriv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt R' (R'' t) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) ^ (α - 1)) ((α - 1) * (1 + t) ^ (α - 2)) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const (p := α - 1)
        (Or.inl hpos.ne') using 1
      simp only [zero_add, one_mul]
      rw [show (α - 1) - 1 = α - 2 by ring]
      rfl
    have hd2 := (hasDerivAt_const t α).mul hd1
    have hd3 := (hasDerivAt_const t α).add ((hasDerivAt_const t (α * (α - 1))).mul (hasDerivAt_id t))
    convert hd2.sub hd3 using 1
    simp [R'']; ring
  have hR'_bound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |R' t| ≤ C * |t| ^ 2 :=
    fun t ht => mvt_abs_bound hC (by simp [R']) hR'_deriv hR''_bound ht
  have hR_deriv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt R (R' t) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) ^ α) (α * (1 + t) ^ (α - 1)) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const (p := α)
        (Or.inl hpos.ne') using 1
      simp only [zero_add, one_mul]
      rfl
    have hd2 := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_const t α).mul (hasDerivAt_id t))
    have hd3 := (hasDerivAt_const t (α * (α - 1) / 2)).mul ((hasDerivAt_id t).pow 2)
    convert hd1.sub (hd2.add hd3) using 1
    simp [R']; ring
  have hR_bound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |R t| ≤ C * |t| ^ 3 :=
    fun t ht => mvt_abs_bound hC (by simp [R]) hR_deriv hR'_bound ht
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with x hx_ball hx_ne
  have hx0 : x ≠ 0 := hx_ne
  have hx_mem : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [Real.dist_eq, sub_zero] at hx_ball
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h_eq : ((1 + x) ^ α - 1) / x - (α - α * (1 - α) / 2 * x) = R x / x := by
    simp only [R]
    field_simp [hx0]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h_eq, abs_div, abs_sq]
  rw [div_le_iff₀ (abs_pos.mpr hx0)]
  calc |R x| ≤ C * |x| ^ 3 := hR_bound x hx_mem
    _ = C * x ^ 2 * |x| := by rw [pow_succ, sq_abs]; ring

theorem prop_alpha_taylor_isLittleO (α : ℝ) :
    (fun x : ℝ => ((1 + x) ^ α - 1) / x - (α - α * (1 - α) / 2 * x))
      =o[𝓝[≠] (0 : ℝ)] (fun x : ℝ => x) := by
  have hbig := prop_alpha_taylor_isBigO α
  have hsq : (fun x : ℝ => x ^ 2) =o[𝓝[≠] (0 : ℝ)] (fun x : ℝ => x) := by
    have h1 : (fun x : ℝ => x) =o[𝓝[≠] (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : ℝ) hc)] with x hx
      rw [Real.dist_eq, sub_zero] at hx
      simpa using hx.le
    simpa [pow_two] using h1.mul_isBigO (Asymptotics.isBigO_refl _ _)
  exact hbig.trans_isLittleO hsq

/-! ## Section 3: Proposition 2 (`prop:target`, Target Scaling and Forecast/Regression Scaling) -/

theorem prop_target_eq {c a b W N : ℝ} (ha : a ≠ 0) (hW : 0 < W) (hN : 0 < N) :
    c * (W / N) ^ a * N ^ b = c * (Z_alpha W N (1 - b / a)) ^ a := by
  unfold Z_alpha
  rw [Real.div_rpow hW.le hN.le, Real.div_rpow hW.le (Real.rpow_pos_of_pos hN _).le]
  rw [← Real.rpow_mul hN.le]
  have hexp : (1 - b / a) * a = a - b := by field_simp [ha]
  rw [hexp, Real.rpow_sub hN]
  have hNb : N ^ b ≠ 0 := (Real.rpow_pos_of_pos hN b).ne'
  have hNa : N ^ a ≠ 0 := (Real.rpow_pos_of_pos hN a).ne'
  field_simp [hNb, hNa]

theorem prop_target_order_equiv {c a b W₁ N₁ W₂ N₂ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hW₁ : 0 < W₁) (hN₁ : 0 < N₁) (hW₂ : 0 < W₂) (hN₂ : 0 < N₂) :
    c * (W₁ / N₁) ^ a * N₁ ^ b < c * (W₂ / N₂) ^ a * N₂ ^ b ↔
      Z_alpha W₁ N₁ (1 - b / a) < Z_alpha W₂ N₂ (1 - b / a) := by
  rw [prop_target_eq ha.ne' hW₁ hN₁, prop_target_eq ha.ne' hW₂ hN₂]
  rw [mul_lt_mul_iff_right₀ hc]
  have hZ₁ : 0 ≤ Z_alpha W₁ N₁ (1 - b / a) := by unfold Z_alpha; positivity
  have hZ₂ : 0 ≤ Z_alpha W₂ N₂ (1 - b / a) := by unfold Z_alpha; positivity
  exact Real.rpow_lt_rpow_iff hZ₁ hZ₂ ha

theorem prop_target_forecast_log {W N c₁ c₂ κ β : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Real.log (c₁ * (W / N) ^ κ * (c₂ * N ^ β)) =
      κ * Real.log W + (β - κ) * Real.log N + Real.log (c₁ * c₂) := by
  have hr : 0 < W / N := div_pos hW hN
  have h1 : 0 < (W / N) ^ κ := Real.rpow_pos_of_pos hr κ
  have h2 : 0 < N ^ β := Real.rpow_pos_of_pos hN β
  have hrewrite : c₁ * (W / N) ^ κ * (c₂ * N ^ β) = (c₁ * c₂) * ((W / N) ^ κ * N ^ β) := by ring
  rw [hrewrite, Real.log_mul (mul_pos hc₁ hc₂).ne' (mul_pos h1 h2).ne']
  rw [Real.log_mul h1.ne' h2.ne', Real.log_rpow hr, Real.log_rpow hN, Real.log_div hW.ne' hN.ne']
  ring

theorem prop_target_regression_implied {W N c_W c_N : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hcW : c_W ≠ 0) :
    c_W * Real.log W + c_N * Real.log N = c_W * Real.log (Z_alpha W N (-c_N / c_W)) := by
  unfold Z_alpha
  have hNpow : 0 < N ^ (-c_N / c_W) := Real.rpow_pos_of_pos hN _
  rw [Real.log_div hW.ne' hNpow.ne', Real.log_rpow hN]
  field_simp [hcW]
  ring

/-- Section 3.2 (`sec:target`) & Table 6 (`tab:forecast`): when `κ > 0`, the forecast
exponent `1 - β/κ` clips to `0` (`≤ 0`) if and only if durability persists at least as strongly
as rate (`κ ≤ β`). -/
theorem prop_target_forecast_clip {κ β : ℝ} (hκ : 0 < κ) :
    1 - β / κ ≤ 0 ↔ κ ≤ β := by
  rw [sub_nonpos, one_le_div hκ]

/-- Section 5.1 (`sec:benchmarks`): when `c_W > 0`, ranking by the log-linear regression score
`c_W log W + c_N log N` is equivalent to ranking by `Z_alpha` at `-c_N / c_W`. -/
theorem prop_target_regression_order_equiv {W₁ N₁ W₂ N₂ c_W c_N : ℝ}
    (hW₁ : 0 < W₁) (hN₁ : 0 < N₁) (hW₂ : 0 < W₂) (hN₂ : 0 < N₂) (hcW : 0 < c_W) :
    c_W * Real.log W₁ + c_N * Real.log N₁ < c_W * Real.log W₂ + c_N * Real.log N₂ ↔
      Z_alpha W₁ N₁ (-c_N / c_W) < Z_alpha W₂ N₂ (-c_N / c_W) := by
  rw [prop_target_regression_implied hW₁ hN₁ hcW.ne',
      prop_target_regression_implied hW₂ hN₂ hcW.ne',
      mul_lt_mul_iff_right₀ hcW]
  have hZ₁ : 0 < Z_alpha W₁ N₁ (-c_N / c_W) := by unfold Z_alpha; positivity
  have hZ₂ : 0 < Z_alpha W₂ N₂ (-c_N / c_W) := by unfold Z_alpha; positivity
  exact Real.log_lt_log_iff hZ₁ hZ₂

/-! ## Section 4: Proposition 3 (`prop:frequentist`, The z-Statistic Member) -/

section Frequentist

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem prop_frequentist_mean {n : ℕ} (hn : 0 < n) (w : Fin n → Ω → ℝ)
    {r α : ℝ} (hint : ∀ i, Integrable (w i) μ) (hmean : ∀ i, ∫ ω, w i ω ∂μ = r) :
    ∫ ω, Z_alpha (∑ i, w i ω) (n : ℝ) α ∂μ = r * (n : ℝ) ^ (1 - α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : (fun ω => Z_alpha (∑ i, w i ω) (n : ℝ) α) = fun ω => (∑ i, w i ω) / (n : ℝ) ^ α := rfl
  rw [heq, integral_div, integral_finset_sum Finset.univ fun i _ => hint i]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.rpow_sub hn_pos, Real.rpow_one]
  have hpow : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
  field_simp [hpow]

theorem prop_frequentist_var {n : ℕ} (hn : 0 < n) (w : Fin n → Ω → ℝ)
    {σ α : ℝ} (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → cov[w i, w j; μ] = 0) :
    variance (fun ω => Z_alpha (∑ i, w i ω) (n : ℝ) α) μ =
      (σ * (n : ℝ) ^ ((1 / 2 : ℝ) - α)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : (fun ω => Z_alpha (∑ i, w i ω) (n : ℝ) α) =
      fun ω => ((n : ℝ) ^ α)⁻¹ * (∑ i, w i ω) := by
    ext ω; unfold Z_alpha; rw [div_eq_inv_mul]
  rw [heq, variance_const_mul, variance_fun_sum hL2]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, cov[w i, w j; μ] = (n : ℝ) * σ ^ 2 := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, cov[w i, w j; μ] = σ ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hL2 i).aemeasurable, hvar i]
      · intro j _ hji; exact huncorr i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  have hpow_half : (n : ℝ) ^ ((1 / 2 : ℝ) - α) * (n : ℝ) ^ ((1 / 2 : ℝ) - α) =
      (n : ℝ) * ((n : ℝ) ^ α)⁻¹ ^ 2 := by
    rw [← Real.rpow_add hn_pos]
    have hexp : ((1 / 2 : ℝ) - α) + ((1 / 2 : ℝ) - α) = 1 - 2 * α := by ring
    rw [hexp, Real.rpow_sub hn_pos, Real.rpow_one, mul_comm (2 : ℝ) α,
      Real.rpow_mul hn_pos.le, Real.rpow_two]
    have hne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
    field_simp [hne]
  calc (((n : ℝ) ^ α)⁻¹) ^ 2 * ((n : ℝ) * σ ^ 2)
      = σ ^ 2 * ((n : ℝ) * (((n : ℝ) ^ α)⁻¹) ^ 2) := by ring
    _ = σ ^ 2 * ((n : ℝ) ^ ((1 / 2 : ℝ) - α) * (n : ℝ) ^ ((1 / 2 : ℝ) - α)) := by rw [← hpow_half]
    _ = (σ * (n : ℝ) ^ ((1 / 2 : ℝ) - α)) ^ 2 := by ring

theorem prop_frequentist_sd {n : ℕ} (hn : 0 < n) (w : Fin n → Ω → ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → cov[w i, w j; μ] = 0) :
    Real.sqrt (variance (fun ω => Z_alpha (∑ i, w i ω) (n : ℝ) α) μ) =
      σ * (n : ℝ) ^ ((1 / 2 : ℝ) - α) := by
  rw [prop_frequentist_var hn w hL2 hvar huncorr]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ σ * (n : ℝ) ^ ((1 / 2 : ℝ) - α) :=
    mul_nonneg hσ.le (Real.rpow_pos_of_pos hn_pos _).le
  exact Real.sqrt_sq hnonneg

theorem prop_frequentist_snr {r σ N α : ℝ} (hσ : σ ≠ 0) (hN : 0 < N) :
    (r * N ^ (1 - α)) / (σ * N ^ ((1 / 2 : ℝ) - α)) = r * Real.sqrt N / σ := by
  rw [Real.sqrt_eq_rpow]
  have hsub : N ^ (1 - α) / N ^ ((1 / 2 : ℝ) - α) = N ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_sub hN]
    congr 1; ring
  calc (r * N ^ (1 - α)) / (σ * N ^ ((1 / 2 : ℝ) - α))
      = (r / σ) * (N ^ (1 - α) / N ^ ((1 / 2 : ℝ) - α)) := by field_simp [hσ]
    _ = (r / σ) * N ^ (1 / 2 : ℝ) := by rw [hsub]
    _ = r * N ^ (1 / 2 : ℝ) / σ := by ring

theorem prop_frequentist_part_a {W N σ : ℝ} (hN : 0 < N) (hσ : σ ≠ 0) :
    (W / N) / (σ / Real.sqrt N) = Z_alpha W N (1 / 2) / σ := by
  unfold Z_alpha
  rw [← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  have hsne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  field_simp [hN.ne', hσ, hsne]
  rw [Real.sq_sqrt hN.le]

theorem prop_frequentist_part_b {σ α : ℝ} (hσ : 0 < σ) :
    (∀ N₁ N₂ : ℝ, 0 < N₁ → 0 < N₂ →
      σ * N₁ ^ ((1 / 2 : ℝ) - α) = σ * N₂ ^ ((1 / 2 : ℝ) - α)) ↔ α = 1 / 2 := by
  constructor
  · intro h
    have heq := h 2 1 (by norm_num) zero_lt_one
    rw [mul_left_cancel_iff_of_pos hσ, Real.one_rpow] at heq
    by_contra hne
    have hexp : (1 / 2 : ℝ) - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rcases lt_or_gt_of_ne hexp with hlt | hgt
    · have : (2 : ℝ) ^ ((1 / 2 : ℝ) - α) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      rw [Real.rpow_zero] at this
      linarith
    · have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) - α) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgt
      rw [Real.rpow_zero] at this
      linarith
  · rintro rfl N₁ N₂ _ _
    simp

/-- Section 7 & Appendix H (`app:uncert`): relative sampling noise `SD(Z_α) / E[Z_α] = σ / (r √n)`
is invariant across all `α`. -/
theorem prop_frequentist_rel_sd_invariant {n : ℕ} (hn : 0 < n) (w : Fin n → Ω → ℝ)
    {r σ α : ℝ} (hr : r ≠ 0) (hσ : 0 < σ)
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, ∫ ω, w i ω ∂μ = r)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → cov[w i, w j; μ] = 0) :
    Real.sqrt (variance (fun ω => Z_alpha (∑ i, w i ω) (n : ℝ) α) μ) /
      (∫ ω, Z_alpha (∑ i, w i ω) (n : ℝ) α ∂μ) =
    σ / (r * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint : ∀ i, Integrable (w i) μ := fun i => (hL2 i).integrable one_le_two
  rw [prop_frequentist_sd hn w hσ hL2 hvar huncorr,
      prop_frequentist_mean hn w hint hmean, Real.sqrt_eq_rpow]
  have hpow : (n : ℝ) ^ ((1 / 2 : ℝ) - α) / (n : ℝ) ^ (1 - α) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1; ring
  have h1 : (n : ℝ) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have h2 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  calc (σ * (n : ℝ) ^ ((1 / 2 : ℝ) - α)) / (r * (n : ℝ) ^ (1 - α))
      = (σ / r) * ((n : ℝ) ^ ((1 / 2 : ℝ) - α) / (n : ℝ) ^ (1 - α)) := by field_simp [hr, h1]
    _ = (σ / r) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hpow]
    _ = σ / (r * (n : ℝ) ^ (1 / 2 : ℝ)) := by field_simp [hr, h2]

/-- Section 3.3 (`sec:zstat`, noise boundary): non-negative pairwise covariances across events
imply `Var(W) ≥ n σ²`. -/
theorem prop_frequentist_nonneg_cov_var_ge {n : ℕ} (w : Fin n → Ω → ℝ)
    {σ : ℝ} (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → 0 ≤ cov[w i, w j; μ]) :
    (n : ℝ) * σ ^ 2 ≤ variance (fun ω => ∑ i, w i ω) μ := by
  rw [variance_fun_sum hL2]
  have hrow : ∀ i : Fin n, σ ^ 2 ≤ ∑ j : Fin n, cov[w i, w j; μ] := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => cov[w i, w j; μ]) (Finset.mem_univ i),
        covariance_self (hL2 i).aemeasurable, hvar i]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
      hcov i j (Finset.ne_of_mem_erase hj).symm)
  calc (n : ℝ) * σ ^ 2
      = ∑ _i : Fin n, σ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, cov[w i, w j; μ] :=
        Finset.sum_le_sum fun i _ => hrow i

/-- Section 3.3 (`sec:zstat`, noise boundary): non-negative pairwise covariances imply
`SD(W) ≥ σ √n`. -/
theorem prop_frequentist_nonneg_cov_sd_ge {n : ℕ} (w : Fin n → Ω → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → 0 ≤ cov[w i, w j; μ]) :
    σ * Real.sqrt (n : ℝ) ≤ Real.sqrt (variance (fun ω => ∑ i, w i ω) μ) := by
  have hge := prop_frequentist_nonneg_cov_var_ge w hL2 hvar hcov
  have hsqrt := Real.sqrt_le_sqrt hge
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hσ, mul_comm] at hsqrt
  exact hsqrt

/-- Section 3.3 (`sec:zstat`): any model with `Var(W) < n σ²` requires strictly negative
covariance between some pair of distinct events. -/
theorem prop_frequentist_sublinear_var_exists_neg_cov {n : ℕ} (w : Fin n → Ω → ℝ)
    {σ : ℝ} (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hlt : variance (fun ω => ∑ i, w i ω) μ < (n : ℝ) * σ ^ 2) :
    ∃ i j, i ≠ j ∧ cov[w i, w j; μ] < 0 := by
  by_contra h
  push_neg at h
  exact absurd (prop_frequentist_nonneg_cov_var_ge w hL2 hvar h) (not_le_of_gt hlt)

/-- Section 3.3 (`sec:zstat`): if `SD(W) = σ n^α` with `α < 1/2` (`n ≥ 2`, `σ > 0`),
there must exist negatively correlated events `i ≠ j` with `Cov(w_i, w_j) < 0`. -/
theorem prop_frequentist_sub_sqrt_sd_exists_neg_cov {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Ω → ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hα : α < 1 / 2)
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hsd : Real.sqrt (variance (fun ω => ∑ i, w i ω) μ) = σ * (n : ℝ) ^ α) :
    ∃ i j, i ≠ j ∧ cov[w i, w j; μ] < 0 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hvar_eq : variance (fun ω => ∑ i, w i ω) μ = σ ^ 2 * (n : ℝ) ^ (2 * α) := by
    have hsq := congrArg (· ^ 2) hsd
    dsimp only at hsq
    rw [Real.sq_sqrt (variance_nonneg _ _), mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2,
        ← Real.rpow_mul hn_pos.le] at hsq
    rw [show α * ((2 : ℕ) : ℝ) = 2 * α by ring] at hsq
    exact hsq
  have hpow_lt : (n : ℝ) ^ (2 * α) < (n : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith : 2 * α < 1)
  have hlt : variance (fun ω => ∑ i, w i ω) μ < (n : ℝ) * σ ^ 2 := by
    rw [hvar_eq, mul_comm (n : ℝ) (σ ^ 2)]
    exact mul_lt_mul_of_pos_left hpow_lt (sq_pos_of_pos hσ)
  exact prop_frequentist_sublinear_var_exists_neg_cov w hL2 hvar hlt

/-- Section 3.3 (`sec:zstat`): persistent positive covariance (`Cov ≥ c > 0` for `i ≠ j`,
`n ≥ 2`) pushes total variance strictly above `n σ²`. -/
theorem prop_frequentist_pos_cov_var_gt {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Ω → ℝ)
    {σ c : ℝ} (hc : 0 < c) (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → c ≤ cov[w i, w j; μ]) :
    (n : ℝ) * σ ^ 2 + (n : ℝ) * ((n : ℝ) - 1) * c ≤ variance (fun ω => ∑ i, w i ω) μ ∧
      (n : ℝ) * σ ^ 2 < variance (fun ω => ∑ i, w i ω) μ := by
  have hle : (n : ℝ) * σ ^ 2 + (n : ℝ) * ((n : ℝ) - 1) * c ≤
      variance (fun ω => ∑ i, w i ω) μ := by
    rw [variance_fun_sum hL2]
    have hcard : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hrow : ∀ i : Fin n, σ ^ 2 + ((n : ℝ) - 1) * c ≤ ∑ j : Fin n, cov[w i, w j; μ] := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j => cov[w i, w j; μ]) (Finset.mem_univ i),
          covariance_self (hL2 i).aemeasurable, hvar i]
      have hsum : ((n : ℝ) - 1) * c ≤ ∑ j ∈ Finset.univ.erase i, cov[w i, w j; μ] :=
        calc ((n : ℝ) - 1) * c
            = ∑ _j ∈ Finset.univ.erase i, c := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard i]
          _ ≤ ∑ j ∈ Finset.univ.erase i, cov[w i, w j; μ] :=
              Finset.sum_le_sum fun j hj => hcov i j (Finset.ne_of_mem_erase hj).symm
      linarith
    calc (n : ℝ) * σ ^ 2 + (n : ℝ) * ((n : ℝ) - 1) * c
        = ∑ _i : Fin n, (σ ^ 2 + ((n : ℝ) - 1) * c) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, cov[w i, w j; μ] :=
          Finset.sum_le_sum fun i _ => hrow i
  refine ⟨hle, ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) * c := mul_pos (mul_pos hn_pos hn_sub) hc
  linarith

end Frequentist

/-! ## Section 5: Proposition 4 (`prop:gamma`, Convex Season Value) -/

theorem prop_gamma_val {W N E γ : ℝ} (hγ : 1 ≤ γ) (hW : 0 ≤ W) (hN : 0 < N) (hE : 0 < E) :
    let S := N / E
    let r := W / N
    let α := 1 - 1 / γ
    S * (r * E) ^ γ = E ^ (γ - 1) * W ^ γ * N ^ (1 - γ) ∧
    (S * (r * E) ^ γ) ^ (1 / γ) = E ^ α * Z_alpha W N α ∧
    (S * (r * E) ^ γ) ^ (1 / γ) = W / S ^ α ∧
    gamma α = γ := by
  intro S r α
  have hγpos : 0 < γ := by linarith
  have hEq1 : S * (r * E) ^ γ = E ^ (γ - 1) * W ^ γ * N ^ (1 - γ) := by
    have hrE : r * E = (W * E) / N := by simp only [r]; ring
    rw [hrE, Real.div_rpow (mul_nonneg hW hE.le) hN.le, Real.mul_rpow hW hE.le]
    have hE' : E ^ γ / E = E ^ (γ - 1) := by rw [Real.rpow_sub hE, Real.rpow_one]
    have hN' : N / N ^ γ = N ^ (1 - γ) := by rw [Real.rpow_sub hN, Real.rpow_one]
    calc (N / E) * (W ^ γ * E ^ γ / N ^ γ)
        = (E ^ γ / E) * W ^ γ * (N / N ^ γ) := by ring
      _ = E ^ (γ - 1) * W ^ γ * N ^ (1 - γ) := by rw [hE', hN']
  have hEq2 : (S * (r * E) ^ γ) ^ (1 / γ) = E ^ α * Z_alpha W N α := by
    rw [hEq1]
    have h1 : 0 ≤ E ^ (γ - 1) * W ^ γ :=
      mul_nonneg (Real.rpow_pos_of_pos hE _).le (Real.rpow_nonneg hW _)
    rw [Real.mul_rpow h1 (Real.rpow_pos_of_pos hN _).le,
        Real.mul_rpow (Real.rpow_pos_of_pos hE _).le (Real.rpow_nonneg hW _)]
    rw [← Real.rpow_mul hE.le, ← Real.rpow_mul hW, ← Real.rpow_mul hN.le]
    have ha1 : (γ - 1) * (1 / γ) = α := by simp only [α]; field_simp [hγpos.ne']
    have ha2 : γ * (1 / γ) = 1 := by field_simp [hγpos.ne']
    have ha3 : (1 - γ) * (1 / γ) = -α := by simp only [α]; field_simp [hγpos.ne']; ring
    rw [ha1, ha2, ha3, Real.rpow_one, Real.rpow_neg hN.le]
    unfold Z_alpha
    ring
  have hEq3 : (S * (r * E) ^ γ) ^ (1 / γ) = W / S ^ α := by
    rw [hEq2]
    unfold Z_alpha
    have hS_pow : S ^ α = N ^ α / E ^ α := Real.div_rpow hN.le hE.le α
    rw [hS_pow]
    have hEα : E ^ α ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
    have hNα : N ^ α ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    field_simp [hEα, hNα]
  have hEq4 : gamma α = γ := by
    unfold gamma
    simp only [α]
    have : 1 - (1 - 1 / γ) = 1 / γ := by ring
    rw [this, one_div_one_div]
  exact ⟨hEq1, hEq2, hEq3, hEq4⟩

theorem prop_gamma_order_equiv {W₁ N₁ W₂ N₂ E γ : ℝ}
    (hγ : 1 ≤ γ) (hE : 0 < E) (hW₁ : 0 ≤ W₁) (hN₁ : 0 < N₁) (hW₂ : 0 ≤ W₂) (hN₂ : 0 < N₂) :
    (N₁ / E) * ((W₁ / N₁) * E) ^ γ < (N₂ / E) * ((W₂ / N₂) * E) ^ γ ↔
      Z_alpha W₁ N₁ (1 - 1 / γ) < Z_alpha W₂ N₂ (1 - 1 / γ) := by
  have hγpos : 0 < γ := by linarith
  have hv1 := (prop_gamma_val hγ hW₁ hN₁ hE).2.1
  have hv2 := (prop_gamma_val hγ hW₂ hN₂ hE).2.1
  have h1nn : 0 ≤ (N₁ / E) * ((W₁ / N₁) * E) ^ γ := by positivity
  have h2nn : 0 ≤ (N₂ / E) * ((W₂ / N₂) * E) ^ γ := by positivity
  rw [← Real.rpow_lt_rpow_iff h1nn h2nn (one_div_pos.mpr hγpos)]
  rw [hv1, hv2, mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hE _)]

/-! ## Section 6: Definition 1 (`def:twoway`) and Appendix B / Sec. 6.3 Properties -/

theorem twoway_I_alt_form {W N α : ℝ} (hN : 0 < N) (hα : α < 1) :
    signedPow W (gamma α) / N ^ (gamma α - 1) = signedPow (Z_alpha W N α) (gamma α) := by
  unfold Z_alpha signedPow
  have hNα : 0 < N ^ α := Real.rpow_pos_of_pos hN α
  have hsgn : Real.sign (W / N ^ α) = Real.sign W := by
    rcases lt_trichotomy W 0 with hneg | rfl | hpos
    · rw [Real.sign_of_neg hneg, Real.sign_of_neg (div_neg_of_neg_of_pos hneg hNα)]
    · simp [Real.sign_zero]
    · rw [Real.sign_of_pos hpos, Real.sign_of_pos (div_pos hpos hNα)]
  rw [hsgn, abs_div, abs_of_pos hNα, Real.div_rpow (abs_nonneg W) hNα.le]
  rw [← Real.rpow_mul hN.le, alpha_mul_gamma hα.ne]
  ring

theorem twoway_single_role_right {W₁ N₁ N₂ α : ℝ} (hN₁ : 0 < N₁) (hα : α < 1) :
    Z_twoway W₁ N₁ 0 N₂ α = Z_alpha W₁ N₁ α := by
  unfold Z_twoway I_twoway
  have hg : 0 < gamma α := gamma_pos hα
  rw [signedPow_zero_left hg, zero_div, add_zero, twoway_I_alt_form hN₁ hα]
  unfold signedPow
  have hsgn : Real.sign (Real.sign (Z_alpha W₁ N₁ α) * |Z_alpha W₁ N₁ α| ^ gamma α) =
      Real.sign (Z_alpha W₁ N₁ α) := by
    rcases lt_trichotomy (Z_alpha W₁ N₁ α) 0 with hneg | h0 | hpos
    · have hpow : 0 < |Z_alpha W₁ N₁ α| ^ gamma α := Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) _
      rw [Real.sign_of_neg hneg, Real.sign_of_neg (by linarith)]
    · simp [h0, Real.sign_zero, Real.zero_rpow hg.ne']
    · have hpow : 0 < |Z_alpha W₁ N₁ α| ^ gamma α := Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') _
      rw [Real.sign_of_pos hpos, one_mul, Real.sign_of_pos hpow]
  rw [hsgn, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_ne (Z_alpha W₁ N₁ α) 0 with h0 | hne
  · simp [h0, Real.zero_rpow hg.ne']
  · have habs_sgn : |Real.sign (Z_alpha W₁ N₁ α)| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero _ hne with h | h <;> simp [h]
    rw [habs_sgn, one_mul, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hg.ne', Real.rpow_one]
    exact real_sign_mul_abs _

theorem twoway_single_role_left {W₂ N₁ N₂ α : ℝ} (hN₂ : 0 < N₂) (hα : α < 1) :
    Z_twoway 0 N₁ W₂ N₂ α = Z_alpha W₂ N₂ α := by
  have hcomm : Z_twoway 0 N₁ W₂ N₂ α = Z_twoway W₂ N₂ 0 N₁ α := by
    unfold Z_twoway I_twoway; rw [add_comm]
  rw [hcomm]
  exact twoway_single_role_right hN₂ hα

theorem twoway_alpha_zero (W₁ N₁ W₂ N₂ : ℝ) :
    Z_twoway W₁ N₁ W₂ N₂ 0 = W₁ + W₂ := by
  unfold Z_twoway I_twoway
  have hg : gamma 0 = 1 := by unfold gamma; norm_num
  rw [hg, sub_self, Real.rpow_zero, Real.rpow_zero, div_one, div_one, one_div_one,
      signedPow_one_right, signedPow_one_right, signedPow_one_right]

theorem twoway_pos_ratio_bound {Z₁ Z₂ α : ℝ}
    (hZ₁ : 0 < Z₁) (hZ₂ : 0 ≤ Z₂) (hle : Z₂ ≤ Z₁) (h1 : α < 1) :
    (Z₁ ^ (gamma α) + Z₂ ^ (gamma α)) ^ (1 / gamma α) =
      Z₁ * (1 + (Z₂ / Z₁) ^ (gamma α)) ^ (1 / gamma α) ∧
    (Z₁ ^ (gamma α) + Z₂ ^ (gamma α)) ^ (1 / gamma α) ≤ 2 ^ (1 - α) * Z₁ := by
  have hg : 0 < gamma α := gamma_pos h1
  have heq : (Z₁ ^ gamma α + Z₂ ^ gamma α) ^ (1 / gamma α) =
      Z₁ * (1 + (Z₂ / Z₁) ^ gamma α) ^ (1 / gamma α) := by
    have hfac : Z₁ ^ gamma α + Z₂ ^ gamma α = Z₁ ^ gamma α * (1 + (Z₂ / Z₁) ^ gamma α) := by
      rw [Real.div_rpow hZ₂ hZ₁.le]
      have hne : Z₁ ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos hZ₁ _).ne'
      field_simp [hne]
    rw [hfac, Real.mul_rpow (Real.rpow_pos_of_pos hZ₁ _).le (by positivity),
        ← Real.rpow_mul hZ₁.le, mul_one_div_cancel hg.ne', Real.rpow_one]
  refine ⟨heq, ?_⟩
  rw [heq, mul_comm Z₁]
  gcongr
  rw [← one_div_gamma]
  refine Real.rpow_le_rpow (by positivity) ?_ (one_div_pos.mpr hg).le
  have hr : Z₂ / Z₁ ≤ 1 := (div_le_one hZ₁).mpr hle
  have : (Z₂ / Z₁) ^ gamma α ≤ (1 : ℝ) ^ gamma α :=
    Real.rpow_le_rpow (div_nonneg hZ₂ hZ₁.le) hr hg.le
  linarith [Real.one_rpow (gamma α)]

theorem stouffer_eq_zpool {W_pos PA W_pitch BF : ℝ} (hPA : 0 < PA) (hBF : 0 < BF) :
    (Real.sqrt PA * Z_alpha W_pos PA (1 / 2) + Real.sqrt BF * Z_alpha W_pitch BF (1 / 2)) /
      Real.sqrt (PA + BF) = Z_pool W_pos PA W_pitch BF (1 / 2) := by
  unfold Z_alpha Z_pool
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt PA ≠ 0 := (Real.sqrt_pos.mpr hPA).ne'
  have h2 : Real.sqrt BF ≠ 0 := (Real.sqrt_pos.mpr hBF).ne'
  field_simp [h1, h2]

theorem reliever_rate_multiple {r_RP r_SP N c α : ℝ} (hN : 0 < N) (hc : 0 < c) :
    r_RP * (N / c) ^ (1 - α) = r_SP * N ^ (1 - α) ↔ r_RP = c ^ (1 - α) * r_SP := by
  rw [Real.div_rpow hN.le hc.le]
  have hNpow : N ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  have hcpow : c ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  constructor <;> intro h
  · have h1 : r_RP / c ^ (1 - α) = r_SP := by
      apply mul_right_cancel₀ hNpow
      linarith [show r_RP * (N ^ (1 - α) / c ^ (1 - α)) = (r_RP / c ^ (1 - α)) * N ^ (1 - α) by ring]
    rw [(div_eq_iff hcpow).mp h1, mul_comm]
  · rw [h]; field_simp [hcpow]

/-- Section 6.4 (`sec:twoway_empirical`): exact two-coordinate positive ratio formula for
`Z_{α,2D}` with `Z₁ ≥ Z₂ ≥ 0` and `ρ = Z₂/Z₁`: equals `Z₁ (1 + ρ^γ)^(1/γ)`, lies in
`[Z₁, 2^(1-α) Z₁]`, equals `Z₁` iff `Z₂ = 0`, and equals `2^(1-α) Z₁` iff `ρ = 1`. -/
theorem twoway_pos_ratio_exact {W₁ N₁ W₂ N₂ α : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hα : α < 1)
    (hZ₁ : 0 < Z_alpha W₁ N₁ α) (hZ₂ : 0 ≤ Z_alpha W₂ N₂ α)
    (hle : Z_alpha W₂ N₂ α ≤ Z_alpha W₁ N₁ α) :
    let Z₁ := Z_alpha W₁ N₁ α
    let Z₂ := Z_alpha W₂ N₂ α
    let ρ := Z₂ / Z₁
    Z_twoway W₁ N₁ W₂ N₂ α = Z₁ * (1 + ρ ^ gamma α) ^ (1 / gamma α) ∧
    (Z₁ ≤ Z_twoway W₁ N₁ W₂ N₂ α ∧ (Z_twoway W₁ N₁ W₂ N₂ α = Z₁ ↔ Z₂ = 0)) ∧
    (Z_twoway W₁ N₁ W₂ N₂ α ≤ 2 ^ (1 - α) * Z₁ ∧ (Z_twoway W₁ N₁ W₂ N₂ α = 2 ^ (1 - α) * Z₁ ↔ ρ = 1)) := by
  intro Z₁ Z₂ ρ
  have hg : 0 < gamma α := gamma_pos hα
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  have hW₁ : 0 ≤ W₁ := by
    have hpow : 0 < N₁ ^ α := Real.rpow_pos_of_pos hN₁ α
    calc 0 ≤ Z₁ * N₁ ^ α := by positivity
      _ = W₁ := div_mul_cancel₀ W₁ hpow.ne'
  have hW₂ : 0 ≤ W₂ := by
    have hpow : 0 < N₂ ^ α := Real.rpow_pos_of_pos hN₂ α
    calc 0 ≤ Z₂ * N₂ ^ α := by positivity
      _ = W₂ := div_mul_cancel₀ W₂ hpow.ne'
  have hI : I_twoway W₁ N₁ W₂ N₂ α = Z₁ ^ gamma α + Z₂ ^ gamma α := by
    unfold I_twoway
    rw [twoway_I_alt_form hN₁ hα, twoway_I_alt_form hN₂ hα,
        signedPow_nonneg hZ₁.le hg, signedPow_nonneg hZ₂ hg]
  have hInn : 0 ≤ I_twoway W₁ N₁ W₂ N₂ α := by rw [hI]; positivity
  have hZtw : Z_twoway W₁ N₁ W₂ N₂ α = (Z₁ ^ gamma α + Z₂ ^ gamma α) ^ (1 / gamma α) := by
    unfold Z_twoway
    rw [signedPow_nonneg hInn hinv, hI]
  obtain ⟨heq, hle_bound⟩ := twoway_pos_ratio_bound hZ₁ hZ₂ hle hα
  have hform : Z_twoway W₁ N₁ W₂ N₂ α = Z₁ * (1 + ρ ^ gamma α) ^ (1 / gamma α) := by
    rw [hZtw, heq]
  have hρ_nn : 0 ≤ ρ := div_nonneg hZ₂ hZ₁.le
  have hge_Z1 : Z₁ ≤ Z_twoway W₁ N₁ W₂ N₂ α := by
    rw [hform]
    calc Z₁ = Z₁ * (1 : ℝ) ^ (1 / gamma α) := by simp
      _ ≤ Z₁ * (1 + ρ ^ gamma α) ^ (1 / gamma α) := by
          gcongr
          linarith [Real.rpow_nonneg hρ_nn (gamma α)]
  have heq_Z1_iff : Z_twoway W₁ N₁ W₂ N₂ α = Z₁ ↔ Z₂ = 0 := by
    have h1_iff : (1 + ρ ^ gamma α) ^ (1 / gamma α) = 1 ↔ 1 + ρ ^ gamma α = 1 := by
      have h1pow : (1 : ℝ) ^ (1 / gamma α) = 1 := Real.one_rpow _
      calc (1 + ρ ^ gamma α) ^ (1 / gamma α) = 1
          ↔ (1 + ρ ^ gamma α) ^ (1 / gamma α) = (1 : ℝ) ^ (1 / gamma α) := by rw [h1pow]
        _ ↔ 1 + ρ ^ gamma α = 1 :=
            Real.rpow_left_inj (by positivity) zero_le_one hinv.ne'
    rw [hform, mul_eq_left₀ hZ₁.ne', h1_iff]
    constructor
    · intro h
      have hρ0 : ρ ^ gamma α = 0 := by linarith
      rw [Real.rpow_eq_zero_iff_of_nonneg hρ_nn] at hρ0
      exact (div_eq_zero_iff.mp hρ0.1).resolve_right hZ₁.ne'
    · intro h
      have hρ0 : ρ = 0 := by simp [ρ, h]
      rw [hρ0, Real.zero_rpow hg.ne', add_zero]
  have heq_2_iff : Z_twoway W₁ N₁ W₂ N₂ α = 2 ^ (1 - α) * Z₁ ↔ ρ = 1 := by
    rw [hform, mul_comm (2 ^ (1 - α)) Z₁, mul_eq_mul_left_iff, or_iff_left hZ₁.ne',
        ← one_div_gamma, Real.rpow_left_inj (by positivity) (by norm_num) hinv.ne']
    constructor
    · intro h
      have hρ1 : ρ ^ gamma α = 1 := by linarith
      rw [← Real.one_rpow (gamma α), Real.rpow_left_inj hρ_nn zero_le_one hg.ne'] at hρ1
      exact hρ1
    · intro h
      rw [h, Real.one_rpow]
      norm_num
  exact ⟨hform, ⟨hge_Z1, heq_Z1_iff⟩, ⟨hZtw ▸ hle_bound, heq_2_iff⟩⟩

private lemma signedPow_mul_pos {c x p : ℝ} (hc : 0 < c) :
    signedPow (c * x) p = c ^ p * signedPow x p := by
  unfold signedPow
  have hsgn : Real.sign (c * x) = Real.sign x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx)]
    · simp [Real.sign_zero]
    · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hc hx)]
  rw [hsgn, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg x)]
  ring

/-- Scaling all exposures and values in `Z_{α,2D}` by `c > 0` scales the score by `c^(1 - α)`. -/
theorem z_twoway_homogeneous_scaling {c W₁ N₁ W₂ N₂ α : ℝ}
    (hc : 0 < c) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hα : α < 1) :
    Z_twoway (c * W₁) (c * N₁) (c * W₂) (c * N₂) α =
      c ^ (1 - α) * Z_twoway W₁ N₁ W₂ N₂ α := by
  have hg : 0 < gamma α := gamma_pos hα
  have hI : I_twoway (c * W₁) (c * N₁) (c * W₂) (c * N₂) α =
      c * I_twoway W₁ N₁ W₂ N₂ α := by
    unfold I_twoway
    rw [signedPow_mul_pos hc, signedPow_mul_pos hc,
        Real.mul_rpow hc.le hN₁.le, Real.mul_rpow hc.le hN₂.le]
    have hcγ : c ^ gamma α / c ^ (gamma α - 1) = c := by
      rw [Real.rpow_sub hc, Real.rpow_one]
      have hcp : c ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      field_simp [hcp]
    have hN1p : N₁ ^ (gamma α - 1) ≠ 0 := (Real.rpow_pos_of_pos hN₁ _).ne'
    have hN2p : N₂ ^ (gamma α - 1) ≠ 0 := (Real.rpow_pos_of_pos hN₂ _).ne'
    calc c ^ gamma α * signedPow W₁ (gamma α) / (c ^ (gamma α - 1) * N₁ ^ (gamma α - 1)) +
          c ^ gamma α * signedPow W₂ (gamma α) / (c ^ (gamma α - 1) * N₂ ^ (gamma α - 1))
        = (c ^ gamma α / c ^ (gamma α - 1)) * (signedPow W₁ (gamma α) / N₁ ^ (gamma α - 1)) +
          (c ^ gamma α / c ^ (gamma α - 1)) * (signedPow W₂ (gamma α) / N₂ ^ (gamma α - 1)) := by
            ring
      _ = c * (signedPow W₁ (gamma α) / N₁ ^ (gamma α - 1) +
               signedPow W₂ (gamma α) / N₂ ^ (gamma α - 1)) := by rw [hcγ]; ring
  unfold Z_twoway
  rw [hI, signedPow_mul_pos hc, one_div_gamma]

/-- Section 6.4 (`sec:twoway_empirical`, Ruth pooling threshold): pooling a secondary record
`(W₂, N₂)` onto `(W₁, N₁)` raises the score over `Z_α(W₁, N₁)` iff the secondary rate exceeds
`((1 + N₂/N₁)^α - 1) * (N₁/N₂)` times the primary rate (an instance of Proposition 1). -/
theorem zpool_gt_primary_iff {W₁ N₁ W₂ N₂ α : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    Z_pool W₁ N₁ W₂ N₂ α > Z_alpha W₁ N₁ α ↔
      W₂ / N₂ > (((1 + N₂ / N₁) ^ α - 1) * (N₁ / N₂)) * (W₁ / N₁) := by
  have hpool : Z_pool W₁ N₁ W₂ N₂ α = Z_alpha (W₁ + W₂) (N₁ + N₂) α := rfl
  have hfac : ((1 + N₂ / N₁) ^ α - 1) / (N₂ / N₁) =
      ((1 + N₂ / N₁) ^ α - 1) * (N₁ / N₂) := by
    rw [div_eq_mul_inv, inv_div]
  rw [hpool, ← hfac]
  exact prop_alpha_discrete_iff hN₁ hN₂

/-- Section 3.5 (`sec:twoway_theory`): for non-negative concurrent roles and `γ ≥ 1`, adding
WAR within a season before applying convexity gives at least as much value as separating roles. -/
theorem concurrent_season_superadditive {w₁ w₂ γ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hγ : 1 ≤ γ) :
    w₁ ^ γ + w₂ ^ γ ≤ (w₁ + w₂) ^ γ :=
  Real.add_rpow_le_rpow_add hw₁ hw₂ hγ

/-- Section 3.5 (`sec:twoway_theory`): strict superadditivity of `(w₁ + w₂)^γ` for
positive concurrent roles and `γ > 1` (`α > 0`). -/
theorem concurrent_season_strict_superadditive {w₁ w₂ γ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hγ : 1 < γ) :
    w₁ ^ γ + w₂ ^ γ < (w₁ + w₂) ^ γ := by
  set s := w₁ + w₂
  have hs : 0 < s := add_pos hw₁ hw₂
  have hu₁ : w₁ / s < 1 := (div_lt_one hs).mpr (by linarith)
  have hu₂ : w₂ / s < 1 := (div_lt_one hs).mpr (by linarith)
  have h1 : (w₁ / s) ^ γ < w₁ / s := Real.rpow_lt_self_of_lt_one (div_pos hw₁ hs) hu₁ hγ
  have h2 : (w₂ / s) ^ γ < w₂ / s := Real.rpow_lt_self_of_lt_one (div_pos hw₂ hs) hu₂ hγ
  have hsum : (w₁ / s) ^ γ + (w₂ / s) ^ γ < 1 := by
    calc (w₁ / s) ^ γ + (w₂ / s) ^ γ < w₁ / s + w₂ / s := add_lt_add h1 h2
      _ = (w₁ + w₂) / s := by ring
      _ = 1 := div_self hs.ne'
  rw [Real.div_rpow hw₁.le hs.le, Real.div_rpow hw₂.le hs.le, ← add_div,
      div_lt_one (Real.rpow_pos_of_pos hs γ)] at hsum
  exact hsum

/-! ## Section 7: Proposition 5 (`prop:lagrange`) and Remark (`rem:partition`) -/

theorem prop_lagrange_identity {W_pos PA W_pitch BF : ℝ} (hPA : PA ≠ 0) (hBF : BF ≠ 0)
    (hsum : PA + BF ≠ 0) :
    W_pos ^ 2 / PA + W_pitch ^ 2 / BF - (W_pos + W_pitch) ^ 2 / (PA + BF) =
      (PA * BF / (PA + BF)) * (W_pos / PA - W_pitch / BF) ^ 2 := by
  field_simp [hPA, hBF, hsum]
  ring

/-- Exact squared-difference identity of Proposition 5 (`prop:lagrange`, Eq. 13) directly in
terms of `Z_twoway` and `Z_pool` for non-negative coordinates. -/
theorem prop_lagrange_sq_diff {W_pos PA W_pitch BF : ℝ}
    (hWp : 0 ≤ W_pos) (hWq : 0 ≤ W_pitch) (hPA : 0 < PA) (hBF : 0 < BF) :
    Z_twoway W_pos PA W_pitch BF (1 / 2) ^ 2 - Z_pool W_pos PA W_pitch BF (1 / 2) ^ 2 =
      (PA * BF / (PA + BF)) * (W_pos / PA - W_pitch / BF) ^ 2 := by
  have hg : gamma (1 / 2) = 2 := by unfold gamma; norm_num
  have hI : I_twoway W_pos PA W_pitch BF (1 / 2) = W_pos ^ 2 / PA + W_pitch ^ 2 / BF := by
    unfold I_twoway
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    rw [signedPow_nonneg hWp (by norm_num), signedPow_nonneg hWq (by norm_num)]
    rw [Real.rpow_two, Real.rpow_two]
  have hInn : 0 ≤ I_twoway W_pos PA W_pitch BF (1 / 2) := by rw [hI]; positivity
  have hZtw_sq : Z_twoway W_pos PA W_pitch BF (1 / 2) ^ 2 = W_pos ^ 2 / PA + W_pitch ^ 2 / BF := by
    unfold Z_twoway
    rw [hg, signedPow_nonneg hInn (by norm_num), ← Real.sqrt_eq_rpow, Real.sq_sqrt hInn, hI]
  have hZpl_sq : Z_pool W_pos PA W_pitch BF (1 / 2) ^ 2 = (W_pos + W_pitch) ^ 2 / (PA + BF) := by
    unfold Z_pool
    rw [← Real.sqrt_eq_rpow, div_pow, Real.sq_sqrt (add_pos hPA hBF).le]
  rw [hZtw_sq, hZpl_sq]
  exact prop_lagrange_identity hPA.ne' hBF.ne' (add_pos hPA hBF).ne'

theorem prop_lagrange_nonneg {W_pos PA W_pitch BF : ℝ}
    (hWp : 0 ≤ W_pos) (hWq : 0 ≤ W_pitch) (hPA : 0 < PA) (hBF : 0 < BF) :
    Z_twoway W_pos PA W_pitch BF (1 / 2) ≥ Z_pool W_pos PA W_pitch BF (1 / 2) ∧
      (Z_twoway W_pos PA W_pitch BF (1 / 2) = Z_pool W_pos PA W_pitch BF (1 / 2) ↔
        W_pos / PA = W_pitch / BF) := by
  have hg : gamma (1 / 2) = 2 := by unfold gamma; norm_num
  have hI : I_twoway W_pos PA W_pitch BF (1 / 2) = W_pos ^ 2 / PA + W_pitch ^ 2 / BF := by
    unfold I_twoway
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    rw [signedPow_nonneg hWp (by norm_num), signedPow_nonneg hWq (by norm_num)]
    rw [Real.rpow_two, Real.rpow_two]
  have hInn : 0 ≤ I_twoway W_pos PA W_pitch BF (1 / 2) := by rw [hI]; positivity
  have hZtw : Z_twoway W_pos PA W_pitch BF (1 / 2) = Real.sqrt (W_pos ^ 2 / PA + W_pitch ^ 2 / BF) := by
    unfold Z_twoway
    rw [hg, show (1 : ℝ) / 2 = 1 / 2 by norm_num, signedPow_nonneg hInn (by norm_num), hI, Real.sqrt_eq_rpow]
  have hZpl : Z_pool W_pos PA W_pitch BF (1 / 2) = Real.sqrt ((W_pos + W_pitch) ^ 2 / (PA + BF)) := by
    unfold Z_pool
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (add_nonneg hWp hWq)]
  have hid := prop_lagrange_identity (W_pos := W_pos) (W_pitch := W_pitch)
    hPA.ne' hBF.ne' (add_pos hPA hBF).ne'
  have hle : (W_pos + W_pitch) ^ 2 / (PA + BF) ≤ W_pos ^ 2 / PA + W_pitch ^ 2 / BF := by
    have hrem : 0 ≤ (PA * BF / (PA + BF)) * (W_pos / PA - W_pitch / BF) ^ 2 := by positivity
    linarith
  rw [hZtw, hZpl]
  refine ⟨Real.sqrt_le_sqrt hle, ?_⟩
  rw [Real.sqrt_inj (by positivity) (by positivity)]
  constructor
  · intro heq
    have hrem0 : (PA * BF / (PA + BF)) * (W_pos / PA - W_pitch / BF) ^ 2 = 0 := by linarith
    have hc : 0 < PA * BF / (PA + BF) := by positivity
    rw [mul_eq_zero] at hrem0
    rcases hrem0 with h0 | h0
    · exact absurd h0 hc.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro heq
    have hrem0 : (PA * BF / (PA + BF)) * (W_pos / PA - W_pitch / BF) ^ 2 = 0 := by
      simp [heq]
    linarith

theorem prop_lagrange_both_neg {W_pos PA W_pitch BF : ℝ}
    (hWp : W_pos < 0) (hWq : W_pitch < 0) (hPA : 0 < PA) (hBF : 0 < BF) :
    Z_twoway W_pos PA W_pitch BF (1 / 2) ≤ Z_pool W_pos PA W_pitch BF (1 / 2) ∧
      Z_pool W_pos PA W_pitch BF (1 / 2) < 0 := by
  have hg : gamma (1 / 2) = 2 := by unfold gamma; norm_num
  have hI : I_twoway W_pos PA W_pitch BF (1 / 2) = -(W_pos ^ 2 / PA + W_pitch ^ 2 / BF) := by
    unfold I_twoway
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    rw [signedPow_neg hWp, signedPow_neg hWq, Real.rpow_two, Real.rpow_two]
    ring
  have hI_neg : I_twoway W_pos PA W_pitch BF (1 / 2) < 0 := by
    rw [hI]
    have hpos : 0 < W_pos ^ 2 / PA + W_pitch ^ 2 / BF := by
      exact add_pos (div_pos (sq_pos_of_neg hWp) hPA) (div_pos (sq_pos_of_neg hWq) hBF)
    linarith
  have hZtw : Z_twoway W_pos PA W_pitch BF (1 / 2) =
      -Real.sqrt (W_pos ^ 2 / PA + W_pitch ^ 2 / BF) := by
    unfold Z_twoway
    rw [hg, signedPow_neg hI_neg, hI, neg_neg, Real.sqrt_eq_rpow]
  have hZpl : Z_pool W_pos PA W_pitch BF (1 / 2) =
      -Real.sqrt ((W_pos + W_pitch) ^ 2 / (PA + BF)) := by
    unfold Z_pool
    rw [← Real.sqrt_eq_rpow]
    have hsum_neg : W_pos + W_pitch < 0 := by linarith
    have hsq : Real.sqrt ((W_pos + W_pitch) ^ 2) = -(W_pos + W_pitch) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hsum_neg]
    rw [Real.sqrt_div (sq_nonneg _), hsq]
    ring
  have hid := prop_lagrange_identity (W_pos := W_pos) (W_pitch := W_pitch)
    hPA.ne' hBF.ne' (add_pos hPA hBF).ne'
  have hle : (W_pos + W_pitch) ^ 2 / (PA + BF) ≤ W_pos ^ 2 / PA + W_pitch ^ 2 / BF := by
    have hrem : 0 ≤ (PA * BF / (PA + BF)) * (W_pos / PA - W_pitch / BF) ^ 2 := by positivity
    linarith
  rw [hZtw, hZpl]
  refine ⟨neg_le_neg (Real.sqrt_le_sqrt hle), ?_⟩
  rw [neg_lt_zero]
  exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_neg (by linarith)) (add_pos hPA hBF))

theorem rem_partition_general_lagrange {ι : Type*} (s : Finset ι)
    (W N : ι → ℝ) (hN : ∀ j ∈ s, 0 < N j) (hS : 0 < ∑ j ∈ s, N j) :
    (∑ j ∈ s, W j ^ 2 / N j) - (∑ j ∈ s, W j) ^ 2 / (∑ j ∈ s, N j) =
      (1 / (2 * ∑ j ∈ s, N j)) *
        ∑ j ∈ s, ∑ k ∈ s, N j * N k * (W j / N j - W k / N k) ^ 2 ∧
    0 ≤ (∑ j ∈ s, W j ^ 2 / N j) - (∑ j ∈ s, W j) ^ 2 / (∑ j ∈ s, N j) := by
  have hNne : ∀ j ∈ s, N j ≠ 0 := fun j hj => (hN j hj).ne'
  have hterm : ∀ j ∈ s, ∀ k ∈ s,
      N j * N k * (W j / N j - W k / N k) ^ 2 =
        N k * (W j ^ 2 / N j) + N j * (W k ^ 2 / N k) - 2 * W j * W k := by
    intro j hj k hk
    have hj0 := hNne j hj
    have hk0 := hNne k hk
    field_simp [hj0, hk0]
    ring
  have hdouble :
      ∑ j ∈ s, ∑ k ∈ s, N j * N k * (W j / N j - W k / N k) ^ 2 =
        2 * (∑ j ∈ s, N j) * (∑ j ∈ s, W j ^ 2 / N j) - 2 * (∑ j ∈ s, W j) ^ 2 := by
    calc ∑ j ∈ s, ∑ k ∈ s, N j * N k * (W j / N j - W k / N k) ^ 2
        = ∑ j ∈ s, ∑ k ∈ s, (N k * (W j ^ 2 / N j) + N j * (W k ^ 2 / N k) - 2 * W j * W k) := by
          refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hterm j hj k hk
      _ = ∑ j ∈ s, ((∑ k ∈ s, N k * (W j ^ 2 / N j)) + (∑ k ∈ s, N j * (W k ^ 2 / N k)) -
            (∑ k ∈ s, 2 * W j * W k)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ j ∈ s, (∑ k ∈ s, N k) * (W j ^ 2 / N j)) +
          (∑ j ∈ s, N j * (∑ k ∈ s, W k ^ 2 / N k)) -
          (∑ j ∈ s, 2 * W j * (∑ k ∈ s, W k)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = 2 * (∑ j ∈ s, N j) * (∑ j ∈ s, W j ^ 2 / N j) - 2 * (∑ j ∈ s, W j) ^ 2 := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
          ring
  have heq : (∑ j ∈ s, W j ^ 2 / N j) - (∑ j ∈ s, W j) ^ 2 / (∑ j ∈ s, N j) =
      (1 / (2 * ∑ j ∈ s, N j)) *
        ∑ j ∈ s, ∑ k ∈ s, N j * N k * (W j / N j - W k / N k) ^ 2 := by
    rw [hdouble]
    field_simp [hS.ne']
  refine ⟨heq, ?_⟩
  rw [heq]
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_
  exact mul_nonneg (mul_nonneg (hN j hj).le (hN k hk).le) (sq_nonneg _)

/-! ## Section 8: Appendix E (`app:radon`, Radon's Inequality and Power-Mean Bound) -/

theorem radon_inequality {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (W N : ι → ℝ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (hW : ∀ j ∈ s, 0 ≤ W j) (hN : ∀ j ∈ s, 0 < N j) :
    (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) ^ (1 / gamma α) ≥
      (∑ j ∈ s, W j) / (∑ j ∈ s, N j) ^ α := by
  have hgpos : 0 < gamma α := gamma_pos h1
  have hg_ge : 1 ≤ gamma α := one_le_gamma h0 h1
  have hS : 0 < ∑ j ∈ s, N j := Finset.sum_pos hN hs
  let S := ∑ j ∈ s, N j
  let p : ι → ℝ := fun j => N j / S
  let r : ι → ℝ := fun j => W j / N j
  have hp_nonneg : ∀ j ∈ s, 0 ≤ p j := fun j hj => div_nonneg (hN j hj).le hS.le
  have hp_sum : ∑ j ∈ s, p j = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hr_mem : ∀ j ∈ s, r j ∈ Ici (0 : ℝ) := fun j hj => div_nonneg (hW j hj) (hN j hj).le
  have hjensen : (∑ j ∈ s, p j • r j) ^ gamma α ≤ ∑ j ∈ s, p j • (r j ^ gamma α) :=
    (convexOn_rpow hg_ge).map_sum_le hp_nonneg hp_sum hr_mem
  have hjensen' : ((∑ j ∈ s, W j) / S) ^ gamma α ≤
      (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) / S := by
    have hlhs : ∑ j ∈ s, p j • r j = (∑ j ∈ s, W j) / S := by
      simp only [p, r, smul_eq_mul]
      have hterm : ∀ j ∈ s, (N j / S) * (W j / N j) = W j / S := by
        intro j hj; field_simp [(hN j hj).ne', hS.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hrhs : ∑ j ∈ s, p j • (r j ^ gamma α) =
        (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) / S := by
      simp only [p, r, smul_eq_mul, Z_alpha]
      have hterm : ∀ j ∈ s, (N j / S) * (W j / N j) ^ gamma α =
          (W j / N j ^ α) ^ gamma α / S := by
        intro j hj
        rw [Real.div_rpow (hW j hj) (hN j hj).le,
            Real.div_rpow (hW j hj) (Real.rpow_pos_of_pos (hN j hj) _).le,
            ← Real.rpow_mul (hN j hj).le, alpha_mul_gamma h1.ne]
        have hNj : N j ^ (gamma α - 1) = N j ^ gamma α / N j := by
          rw [Real.rpow_sub (hN j hj), Real.rpow_one]
        rw [hNj]
        have h1' : N j ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos (hN j hj) _).ne'
        field_simp [(hN j hj).ne', hS.ne', h1']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    rwa [hlhs, hrhs] at hjensen
  have hW_sum_nn : 0 ≤ ∑ j ∈ s, W j := Finset.sum_nonneg hW
  rw [Real.div_rpow hW_sum_nn hS.le] at hjensen'
  have hmul : (∑ j ∈ s, W j) ^ gamma α / S ^ (gamma α - 1) ≤
      ∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α := by
    have h1' := mul_le_mul_of_nonneg_right hjensen' hS.le
    change ((∑ j ∈ s, W j) ^ gamma α / S ^ gamma α) * S ≤
        ((∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) / S) * S at h1'
    rw [div_mul_cancel₀ _ hS.ne'] at h1'
    have hdenom : (∑ j ∈ s, W j) ^ gamma α / S ^ gamma α * S =
        (∑ j ∈ s, W j) ^ gamma α / S ^ (gamma α - 1) := by
      dsimp only [S]
      rw [Real.rpow_sub hS, Real.rpow_one]
      have hS_pow : (∑ j ∈ s, N j) ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
      field_simp [hS.ne', hS_pow]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hmul (one_div_pos.mpr hgpos).le
  have hlhs_rpow : ((∑ j ∈ s, W j) ^ gamma α / S ^ (gamma α - 1)) ^ (1 / gamma α) =
      (∑ j ∈ s, W j) / S ^ α := by
    rw [Real.div_rpow (Real.rpow_nonneg hW_sum_nn _) (Real.rpow_pos_of_pos hS _).le]
    rw [← Real.rpow_mul hW_sum_nn, ← Real.rpow_mul hS.le]
    rw [mul_one_div_cancel hgpos.ne', Real.rpow_one, mul_one_div, gamma_sub_one_div_gamma h1.ne]
  rwa [hlhs_rpow] at hrpow

theorem radon_equality_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (W N : ι → ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hW : ∀ j ∈ s, 0 ≤ W j) (hN : ∀ j ∈ s, 0 < N j) :
    (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) ^ (1 / gamma α) =
      (∑ j ∈ s, W j) / (∑ j ∈ s, N j) ^ α ↔
    ∀ j ∈ s, ∀ k ∈ s, W j / N j = W k / N k := by
  have hgpos : 0 < gamma α := gamma_pos h1
  have hg_gt : 1 < gamma α := one_lt_gamma h0 h1
  have hS : 0 < ∑ j ∈ s, N j := Finset.sum_pos hN hs
  let S := ∑ j ∈ s, N j
  let p : ι → ℝ := fun j => N j / S
  let r : ι → ℝ := fun j => W j / N j
  have hp_pos : ∀ j ∈ s, 0 < p j := fun j hj => div_pos (hN j hj) hS
  have hp_sum : ∑ j ∈ s, p j = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hr_mem : ∀ j ∈ s, r j ∈ Ici (0 : ℝ) := fun j hj => div_nonneg (hW j hj) (hN j hj).le
  have hlhs_sum : ∑ j ∈ s, p j • r j = (∑ j ∈ s, W j) / S := by
    simp only [p, r, smul_eq_mul]
    have hterm : ∀ j ∈ s, (N j / S) * (W j / N j) = W j / S := by
      intro j hj; field_simp [(hN j hj).ne', hS.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hrhs_sum : ∑ j ∈ s, p j • (r j ^ gamma α) =
      (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) / S := by
    simp only [p, r, smul_eq_mul, Z_alpha]
    have hterm : ∀ j ∈ s, (N j / S) * (W j / N j) ^ gamma α =
        (W j / N j ^ α) ^ gamma α / S := by
      intro j hj
      rw [Real.div_rpow (hW j hj) (hN j hj).le,
          Real.div_rpow (hW j hj) (Real.rpow_pos_of_pos (hN j hj) _).le,
          ← Real.rpow_mul (hN j hj).le, alpha_mul_gamma h1.ne]
      have hNj : N j ^ (gamma α - 1) = N j ^ gamma α / N j := by
        rw [Real.rpow_sub (hN j hj), Real.rpow_one]
      rw [hNj]
      have h1' : N j ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos (hN j hj) _).ne'
      field_simp [(hN j hj).ne', hS.ne', h1']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hW_sum_nn : 0 ≤ ∑ j ∈ s, W j := Finset.sum_nonneg hW
  have hZ_sum_nn : 0 ≤ ∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α :=
    Finset.sum_nonneg fun j hj => Real.rpow_nonneg (div_nonneg (hW j hj) (Real.rpow_pos_of_pos (hN j hj) _).le) _
  have hrpow_eq_iff :
      (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) ^ (1 / gamma α) =
        (∑ j ∈ s, W j) / S ^ α ↔
      (∑ j ∈ s, p j • r j) ^ gamma α = ∑ j ∈ s, p j • (r j ^ gamma α) := by
    rw [hlhs_sum, hrhs_sum]
    have hsub : ((∑ j ∈ s, W j) / S ^ α) =
        ((∑ j ∈ s, W j) ^ gamma α / S ^ (gamma α - 1)) ^ (1 / gamma α) := by
      rw [Real.div_rpow (Real.rpow_nonneg hW_sum_nn _) (Real.rpow_pos_of_pos hS _).le]
      rw [← Real.rpow_mul hW_sum_nn, ← Real.rpow_mul hS.le]
      rw [mul_one_div_cancel hgpos.ne', Real.rpow_one, mul_one_div, gamma_sub_one_div_gamma h1.ne]
    rw [hsub, Real.rpow_left_inj hZ_sum_nn (by positivity) (one_div_pos.mpr hgpos).ne']
    have hpow_sub : S ^ (gamma α - 1) = S ^ gamma α / S := by
      rw [Real.rpow_sub hS, Real.rpow_one]
    rw [Real.div_rpow hW_sum_nn hS.le, hpow_sub]
    have hS_pow : S ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hSne : S ≠ 0 := hS.ne'
    change (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) =
        (∑ j ∈ s, W j) ^ gamma α / (S ^ gamma α / S) ↔
        (∑ j ∈ s, W j) ^ gamma α / S ^ gamma α =
        (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) / S
    constructor <;> intro h
    · rw [h]; field_simp [hSne, hS_pow]
    · have h' := congrArg (· * S) h
      dsimp only at h'
      rw [div_mul_cancel₀ _ hSne] at h'
      rw [← h']
      field_simp [hSne, hS_pow]
  rw [hrpow_eq_iff, (strictConvexOn_rpow hg_gt).map_sum_eq_iff hp_pos hp_sum hr_mem]
  constructor
  · intro h j hj k hk
    change r j = r k
    rw [h j hj, h k hk]
  · intro h j hj
    have hr_eq : ∀ i ∈ s, r i = r j := fun i hi => h i hi j hj
    calc r j = 1 * r j := (one_mul _).symm
      _ = (∑ i ∈ s, p i) * r j := by rw [hp_sum]
      _ = ∑ i ∈ s, p i * r j := Finset.sum_mul _ _ _
      _ = ∑ i ∈ s, p i • r i := Finset.sum_congr rfl fun i hi => by
          rw [smul_eq_mul, hr_eq i hi]

private lemma twoway_nonneg_eq_radon {W_pos PA W_pitch BF α : ℝ}
    (hWp : 0 ≤ W_pos) (hWq : 0 ≤ W_pitch) (hPA : 0 < PA) (hBF : 0 < BF) (h1 : α < 1) :
    Z_twoway W_pos PA W_pitch BF α =
      (∑ j : Fin 2, (Z_alpha (![W_pos, W_pitch] j) (![PA, BF] j) α) ^ gamma α) ^ (1 / gamma α) := by
  have hg : 0 < gamma α := gamma_pos h1
  have hZ1 : 0 ≤ Z_alpha W_pos PA α := by unfold Z_alpha; positivity
  have hZ2 : 0 ≤ Z_alpha W_pitch BF α := by unfold Z_alpha; positivity
  have hI : I_twoway W_pos PA W_pitch BF α =
      (Z_alpha W_pos PA α) ^ gamma α + (Z_alpha W_pitch BF α) ^ gamma α := by
    unfold I_twoway
    rw [twoway_I_alt_form hPA h1, twoway_I_alt_form hBF h1,
        signedPow_nonneg hZ1 hg, signedPow_nonneg hZ2 hg]
  have hInn : 0 ≤ I_twoway W_pos PA W_pitch BF α := by rw [hI]; positivity
  unfold Z_twoway
  rw [signedPow_nonneg hInn (one_div_pos.mpr hg), hI, Fin.sum_univ_two]
  simp

theorem twoway_ge_zpool_all_alpha {W_pos PA W_pitch BF α : ℝ}
    (hWp : 0 ≤ W_pos) (hWq : 0 ≤ W_pitch) (hPA : 0 < PA) (hBF : 0 < BF)
    (h0 : 0 ≤ α) (h1 : α < 1) :
    Z_twoway W_pos PA W_pitch BF α ≥ Z_pool W_pos PA W_pitch BF α := by
  rw [twoway_nonneg_eq_radon hWp hWq hPA hBF h1]
  have hrad := radon_inequality Finset.univ Finset.univ_nonempty ![W_pos, W_pitch] ![PA, BF] h0 h1
    (fun j _ => by fin_cases j <;> simpa) (fun j _ => by fin_cases j <;> simpa)
  have hpool : (∑ j : Fin 2, ![W_pos, W_pitch] j) / (∑ j : Fin 2, ![PA, BF] j) ^ α =
      Z_pool W_pos PA W_pitch BF α := by
    simp [Z_pool, Fin.sum_univ_two]
  rwa [hpool] at hrad

theorem twoway_eq_zpool_iff {W_pos PA W_pitch BF α : ℝ}
    (hWp : 0 ≤ W_pos) (hWq : 0 ≤ W_pitch) (hPA : 0 < PA) (hBF : 0 < BF)
    (h0 : 0 < α) (h1 : α < 1) :
    Z_twoway W_pos PA W_pitch BF α = Z_pool W_pos PA W_pitch BF α ↔
      W_pos / PA = W_pitch / BF := by
  rw [twoway_nonneg_eq_radon hWp hWq hPA hBF h1]
  have hpool : Z_pool W_pos PA W_pitch BF α =
      (∑ j : Fin 2, ![W_pos, W_pitch] j) / (∑ j : Fin 2, ![PA, BF] j) ^ α := by
    simp [Z_pool, Fin.sum_univ_two]
  rw [hpool, radon_equality_iff Finset.univ Finset.univ_nonempty ![W_pos, W_pitch] ![PA, BF] h0 h1
    (fun j _ => by fin_cases j <;> simpa) (fun j _ => by fin_cases j <;> simpa)]
  constructor
  · intro h
    simpa using h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
  · intro h j _ k _
    fin_cases j <;> fin_cases k <;> simp [h]

theorem power_mean_season_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s, w j ^ gamma α) ^ (1 / gamma α) ≥ (s.card : ℝ) ^ (1 / gamma α - 1) * (∑ j ∈ s, w j) ∧
    (s.card : ℝ) ^ (1 / gamma α - 1) * (∑ j ∈ s, w j) = (∑ j ∈ s, w j) / (s.card : ℝ) ^ α := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hrad := radon_inequality s hs w (fun _ => 1) h0 h1 hw (fun _ _ => zero_lt_one)
  have hlhs : (∑ j ∈ s, (Z_alpha (w j) 1 α) ^ gamma α) ^ (1 / gamma α) =
      (∑ j ∈ s, w j ^ gamma α) ^ (1 / gamma α) := by
    simp [Z_alpha]
  have hrhs : (∑ j ∈ s, w j) / (∑ _ ∈ s, (1 : ℝ)) ^ α = (∑ j ∈ s, w j) / (s.card : ℝ) ^ α := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have heq : (s.card : ℝ) ^ (1 / gamma α - 1) * (∑ j ∈ s, w j) =
      (∑ j ∈ s, w j) / (s.card : ℝ) ^ α := by
    rw [one_div_gamma, show (1 - α) - 1 = -α by ring, Real.rpow_neg hcard_pos.le]
    ring
  rw [hlhs, hrhs] at hrad
  exact ⟨by linarith, heq⟩

theorem power_mean_season_eq_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s, w j ^ gamma α) ^ (1 / gamma α) = (∑ j ∈ s, w j) / (s.card : ℝ) ^ α ↔
      ∀ j ∈ s, ∀ k ∈ s, w j = w k := by
  have hrad := radon_equality_iff s hs w (fun _ => 1) h0 h1 hw (fun _ _ => zero_lt_one)
  have hlhs : (∑ j ∈ s, (Z_alpha (w j) 1 α) ^ gamma α) ^ (1 / gamma α) =
      (∑ j ∈ s, w j ^ gamma α) ^ (1 / gamma α) := by
    simp [Z_alpha]
  have hrhs : (∑ j ∈ s, w j) / (∑ _ ∈ s, (1 : ℝ)) ^ α = (∑ j ∈ s, w j) / (s.card : ℝ) ^ α := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, hrhs] at hrad
  simpa only [div_one] using hrad

/-- Appendix E (`app:radon`): strict monotonicity of the two-coordinate `ℓ_p` norm on
positive inputs: for `0 < Z₁, Z₂` and `0 < p < q`, `‖(Z₁, Z₂)‖_q < ‖(Z₁, Z₂)‖_p`. -/
theorem lp_two_strictAnti {Z₁ Z₂ p q : ℝ}
    (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hp : 0 < p) (hpq : p < q) :
    (Z₁ ^ q + Z₂ ^ q) ^ (1 / q) < (Z₁ ^ p + Z₂ ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans hpq
  set M := (Z₁ ^ q + Z₂ ^ q) ^ (1 / q)
  have hM_pos : 0 < M := by positivity
  have hMq : M ^ q = Z₁ ^ q + Z₂ ^ q := by
    dsimp [M]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
  have hZ1_lt_M : Z₁ < M := by
    have hpow : Z₁ ^ q < M ^ q := by
      rw [hMq]
      linarith [Real.rpow_pos_of_pos hZ₂ q]
    exact (Real.rpow_lt_rpow_iff hZ₁.le hM_pos.le hq).mp hpow
  have hZ2_lt_M : Z₂ < M := by
    have hpow : Z₂ ^ q < M ^ q := by
      rw [hMq]
      linarith [Real.rpow_pos_of_pos hZ₁ q]
    exact (Real.rpow_lt_rpow_iff hZ₂.le hM_pos.le hq).mp hpow
  have hu1_pos : 0 < Z₁ / M := div_pos hZ₁ hM_pos
  have hu1_lt : Z₁ / M < 1 := (div_lt_one hM_pos).mpr hZ1_lt_M
  have hu2_pos : 0 < Z₂ / M := div_pos hZ₂ hM_pos
  have hu2_lt : Z₂ / M < 1 := (div_lt_one hM_pos).mpr hZ2_lt_M
  have h1 : (Z₁ / M) ^ q < (Z₁ / M) ^ p :=
    Real.rpow_lt_rpow_of_exponent_gt hu1_pos hu1_lt hpq
  have h2 : (Z₂ / M) ^ q < (Z₂ / M) ^ p :=
    Real.rpow_lt_rpow_of_exponent_gt hu2_pos hu2_lt hpq
  have hsum1 : (Z₁ / M) ^ q + (Z₂ / M) ^ q = 1 := by
    rw [Real.div_rpow hZ₁.le hM_pos.le, Real.div_rpow hZ₂.le hM_pos.le, ← add_div, hMq,
        div_self (by positivity)]
  have hsum2 : (Z₁ / M) ^ p + (Z₂ / M) ^ p = (Z₁ ^ p + Z₂ ^ p) / M ^ p := by
    rw [Real.div_rpow hZ₁.le hM_pos.le, Real.div_rpow hZ₂.le hM_pos.le, add_div]
  have hMp_pos : 0 < M ^ p := Real.rpow_pos_of_pos hM_pos p
  have hMp_lt : M ^ p < Z₁ ^ p + Z₂ ^ p := by
    have hlt : 1 < (Z₁ ^ p + Z₂ ^ p) / M ^ p := by linarith
    exact (one_lt_div hMp_pos).mp hlt
  have hrpow := Real.rpow_lt_rpow (by positivity) hMp_lt (one_div_pos.mpr hp)
  rwa [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow

/-- Appendix E (`app:radon`): for `α < 1/2` (so `0 < γ < 2`, including `α ∈ [0, 1/2)`)
and positive coordinates, Euclidean quadrature is strictly smaller than the `ℓ_γ` combination `Z_{α,2D}`. -/
theorem quadrature_lt_twoway_below_half {W₁ N₁ W₂ N₂ α : ℝ}
    (hhalf : α < 1 / 2)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    Real.sqrt (Z_alpha W₁ N₁ α ^ 2 + Z_alpha W₂ N₂ α ^ 2) < Z_twoway W₁ N₁ W₂ N₂ α := by
  have h1 : α < 1 := by linarith
  have hg_pos : 0 < gamma α := gamma_pos h1
  have hg_lt_two : gamma α < 2 := by
    unfold gamma
    rw [div_lt_iff₀ (sub_pos.mpr h1)]
    linarith
  have hZ₁ : 0 < Z_alpha W₁ N₁ α := by unfold Z_alpha; positivity
  have hZ₂ : 0 < Z_alpha W₂ N₂ α := by unfold Z_alpha; positivity
  have hsqrt : Real.sqrt (Z_alpha W₁ N₁ α ^ 2 + Z_alpha W₂ N₂ α ^ 2) =
      (Z_alpha W₁ N₁ α ^ (2 : ℝ) + Z_alpha W₂ N₂ α ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_two]
  have htw : Z_twoway W₁ N₁ W₂ N₂ α =
      (Z_alpha W₁ N₁ α ^ gamma α + Z_alpha W₂ N₂ α ^ gamma α) ^ (1 / gamma α) := by
    rw [twoway_nonneg_eq_radon hW₁.le hW₂.le hN₁ hN₂ h1, Fin.sum_univ_two]
    simp
  rw [hsqrt, htw]
  exact lp_two_strictAnti hZ₁ hZ₂ hg_pos hg_lt_two

/-- Appendix E (`app:radon`): when rates match (`W₁/N₁ = W₂/N₂ > 0`) and `α ∈ [0, 1/2)`,
Euclidean quadrature scores strictly *below* pooled exposure `Z_pool`. -/
theorem quadrature_lt_zpool_equal_rates {W₁ N₁ W₂ N₂ α : ℝ}
    (h0 : 0 ≤ α) (hhalf : α < 1 / 2)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hrate : W₁ / N₁ = W₂ / N₂) :
    Real.sqrt (Z_alpha W₁ N₁ α ^ 2 + Z_alpha W₂ N₂ α ^ 2) < Z_pool W₁ N₁ W₂ N₂ α := by
  have hlt := quadrature_lt_twoway_below_half hhalf hW₁ hW₂ hN₁ hN₂
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · have htw0 : Z_twoway W₁ N₁ W₂ N₂ 0 = Z_pool W₁ N₁ W₂ N₂ 0 := by
      rw [twoway_alpha_zero]
      simp [Z_pool]
    rwa [htw0] at hlt
  · have heq := (twoway_eq_zpool_iff hW₁.le hW₂.le hN₁ hN₂ hpos (by linarith)).mpr hrate
    rwa [heq] at hlt

/-- Appendix E (`app:radon`): at `α = 0`, Euclidean quadrature is strictly smaller than
total WAR `W₁ + W₂` whenever both coordinates are positive. -/
theorem quadrature_lt_total_war_alpha_zero {W₁ W₂ : ℝ} (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) :
    Real.sqrt (W₁ ^ 2 + W₂ ^ 2) < W₁ + W₂ := by
  have hsq : W₁ ^ 2 + W₂ ^ 2 < (W₁ + W₂) ^ 2 := by nlinarith
  have hlt := Real.sqrt_lt_sqrt (by positivity) hsq
  rwa [Real.sqrt_sq (add_pos hW₁ hW₂).le] at hlt

/-! ## Section 9: Proposition 6 (`prop:null`, Threshold Against a Null Rate) -/

theorem prop_null_hasDerivAt {W : ℝ → ℝ} {r_marg N r₀ α : ℝ}
    (hW : HasDerivAt W r_marg N) (hN : 0 < N) :
    HasDerivAt (fun n => Z_null (W n) n r₀ α)
      (N ^ (-α) * ((r_marg - r₀) - α * (W N / N - r₀))) N := by
  unfold Z_null
  have hnum : HasDerivAt (fun n => W n - r₀ * n) (r_marg - r₀) N := by
    simpa using hW.sub ((hasDerivAt_const N r₀).mul (hasDerivAt_id N))
  have hpow : HasDerivAt (fun n : ℝ => n ^ α) (α * N ^ (α - 1)) N := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl hN.ne')
  have hdiv := hnum.div hpow (Real.rpow_pos_of_pos hN α).ne'
  convert hdiv using 1
  have hNne : N ≠ 0 := hN.ne'
  have hp1 : N ^ α ≠ 0 := (Real.rpow_pos_of_pos hN α).ne'
  have hpow_sub : N ^ (α - 1) = N ^ α / N := by rw [Real.rpow_sub hN, Real.rpow_one]
  have hpow_neg : N ^ (-α) = (N ^ α)⁻¹ := Real.rpow_neg hN.le α
  rw [hpow_sub, hpow_neg]
  field_simp [hNne, hp1]

theorem prop_null_iff {r_marg r_bar r₀ N α : ℝ} (hN : 0 < N) :
    N ^ (-α) * ((r_marg - r₀) - α * (r_bar - r₀)) > 0 ↔
      r_marg > (1 - α) * r₀ + α * r_bar := by
  have hpos : 0 < N ^ (-α) := Real.rpow_pos_of_pos hN (-α)
  rw [gt_iff_lt, gt_iff_lt, mul_pos_iff_of_pos_left hpos]
  constructor <;> intro h <;> linarith

/-- Proposition 6 (`prop:null`, Appendix C): direct derivative equivalence combining
`prop_null_hasDerivAt` and `prop_null_iff`. -/
theorem prop_null_deriv_pos_iff {W : ℝ → ℝ} {r_marg N r₀ α : ℝ}
    (hW : HasDerivAt W r_marg N) (hN : 0 < N) :
    deriv (fun x => Z_null (W x) x r₀ α) N > 0 ↔
      r_marg > (1 - α) * r₀ + α * (W N / N) := by
  rw [(prop_null_hasDerivAt hW hN).deriv]
  exact prop_null_iff hN

theorem prop_null_alpha_eff {r_bar r₀ α : ℝ} (hr : r_bar ≠ 0) :
    ((1 - α) * r₀ + α * r_bar) / r_bar = α + (1 - α) * (r₀ / r_bar) := by
  field_simp [hr]
  ring

/-! ## Section 10: Remark (`rem:interp`, Measure-Theoretic Gaussian KL Divergence) -/

/-- Exact KL divergence between two normal distributions `N(m₁, v)` and `N(m₂, v)`
with common nonzero variance `v` via `InformationTheory.klDiv` and `gaussianReal`. -/
theorem klDiv_gaussianReal_same_var (m₁ m₂ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    InformationTheory.klDiv (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 / (2 * (v : ℝ))) := by
  let μ : Measure ℝ := gaussianReal m₁ v
  let ν : Measure ℝ := gaussianReal m₂ v
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hμ_vol : μ ≪ volume := gaussianReal_absolutelyContinuous m₁ hv
  have hvol_ν : volume ≪ ν := gaussianReal_absolutelyContinuous' m₂ hv
  have hμν : μ ≪ ν := hμ_vol.trans hvol_ν
  have h_rn_right :
      μ.rnDeriv (volume.withDensity (gaussianPDF m₂ v)) =ᵐ[volume]
        fun x => (gaussianPDF m₂ v x)⁻¹ * μ.rnDeriv volume x :=
    Measure.rnDeriv_withDensity_right μ volume (measurable_gaussianPDF m₂ v).aemeasurable
      (ae_of_all _ fun x => (gaussianPDF_pos m₂ hv x).ne')
      (ae_of_all _ fun _ => gaussianPDF_ne_top)
  have h_rn_left : μ.rnDeriv volume =ᵐ[volume] gaussianPDF m₁ v :=
    rnDeriv_gaussianReal m₁ v
  have h_rn : μ.rnDeriv ν =ᵐ[μ] fun x => (gaussianPDF m₂ v x)⁻¹ * gaussianPDF m₁ v x := by
    refine hμ_vol.ae_le ?_
    rw [show ν = volume.withDensity (gaussianPDF m₂ v) from gaussianReal_of_var_ne_zero m₂ hv]
    filter_upwards [h_rn_right, h_rn_left] with x hx1 hx2
    rw [hx1, hx2]
  have h_llr :
      llr μ ν =ᵐ[μ]
        fun x => ((m₁ - m₂) / (v : ℝ)) * x - (m₁ ^ 2 - m₂ ^ 2) / (2 * (v : ℝ)) := by
    filter_upwards [h_rn] with x hx
    change Real.log (μ.rnDeriv ν x).toReal = _
    rw [hx]
    have hpdf2_pos : 0 < gaussianPDFReal m₂ v x := gaussianPDFReal_pos m₂ v x hv
    have hpdf2_ne_top : (gaussianPDF m₂ v x)⁻¹ ≠ ⊤ := by
      rw [ENNReal.inv_ne_top]
      exact (gaussianPDF_pos m₂ hv x).ne'
    have htoReal :
        ((gaussianPDF m₂ v x)⁻¹ * gaussianPDF m₁ v x).toReal =
          gaussianPDFReal m₁ v x / gaussianPDFReal m₂ v x := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, toReal_gaussianPDF, toReal_gaussianPDF,
          inv_mul_eq_div]
    rw [htoReal]
    have hnorm_ne : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hratio :
        gaussianPDFReal m₁ v x / gaussianPDFReal m₂ v x =
          Real.exp (-(x - m₁) ^ 2 / (2 * (v : ℝ)) - -(x - m₂) ^ 2 / (2 * (v : ℝ))) := by
      rw [gaussianPDFReal_def, gaussianPDFReal_def, mul_div_mul_left _ _ hnorm_ne,
          ← Real.exp_sub]
    rw [hratio, Real.log_exp]
    field_simp [hv_pos.ne']
    ring
  have hid : Integrable (fun x : ℝ => x) μ := (memLp_id_gaussianReal (μ := m₁) (v := v) 1).integrable le_rfl
  have h_aff_int :
      Integrable (fun x => ((m₁ - m₂) / (v : ℝ)) * x - (m₁ ^ 2 - m₂ ^ 2) / (2 * (v : ℝ))) μ :=
    (hid.const_mul _).sub (integrable_const _)
  have h_int : Integrable (llr μ ν) μ := h_aff_int.congr h_llr.symm
  have h_integral :
      ∫ x, llr μ ν x ∂μ = (m₁ - m₂) ^ 2 / (2 * (v : ℝ)) := by
    rw [integral_congr_ae h_llr, integral_sub (hid.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, integral_id_gaussianReal]
    have hμ_univ : μ.real univ = 1 := by simp [Measure.real]
    rw [hμ_univ, smul_eq_mul, one_mul]
    field_simp [hv_pos.ne']
    ring
  rw [InformationTheory.klDiv_of_ac_of_integrable hμν h_int, h_integral]
  have hμ_univ : μ.real univ = 1 := by simp [Measure.real]
  have hν_univ : ν.real univ = 1 := by simp [Measure.real]
  rw [hμ_univ, hν_univ]
  ring_nf

/-- Remark (`rem:interp`): for `P = N(W/N, σ²/N)` and `P₀ = N(0, σ²/N)`,
`D_KL(P ‖ P₀) = W² / (2σ²N)` genuinely as `InformationTheory.klDiv` on `gaussianReal`,
and `Z_{1/2} = sgn(W) * σ * √(2 * D_KL(P ‖ P₀))`. -/
theorem kl_gaussian_zwar {W N σ : ℝ} (hN : 0 < N) (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2 / N, by positivity⟩
    InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal 0 v) =
      ENNReal.ofReal (W ^ 2 / (2 * σ ^ 2 * N)) ∧
    Real.sign W * σ * Real.sqrt
        (2 * (InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal 0 v)).toReal) =
      Z_alpha W N (1 / 2) := by
  intro v
  have hv_pos : (0 : ℝ) < (v : ℝ) := by dsimp [v]; positivity
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hkl : InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal 0 v) =
      ENNReal.ofReal (W ^ 2 / (2 * σ ^ 2 * N)) := by
    rw [klDiv_gaussianReal_same_var (W / N) 0 v hv_ne]
    congr 1
    dsimp [v]
    field_simp [hN.ne', hσ.ne']
    ring
  refine ⟨hkl, ?_⟩
  rw [hkl, ENNReal.toReal_ofReal (by positivity)]
  have h2D : 2 * (W ^ 2 / (2 * σ ^ 2 * N)) = W ^ 2 / (σ ^ 2 * N) := by
    field_simp [hσ.ne', hN.ne']
  rw [h2D, Real.sqrt_div (sq_nonneg W), Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg σ),
      Real.sqrt_sq hσ.le, Real.sqrt_eq_rpow]
  have h1 : σ * (|W| / (σ * N ^ (1 / 2 : ℝ))) = |W| / N ^ (1 / 2 : ℝ) := by
    field_simp [hσ.ne']
  calc Real.sign W * σ * (|W| / (σ * N ^ (1 / 2 : ℝ)))
      = Real.sign W * (σ * (|W| / (σ * N ^ (1 / 2 : ℝ)))) := by ring
    _ = Real.sign W * (|W| / N ^ (1 / 2 : ℝ)) := by rw [h1]
    _ = (Real.sign W * |W|) / N ^ (1 / 2 : ℝ) := by ring
    _ = W / N ^ (1 / 2 : ℝ) := by rw [real_sign_mul_abs]
    _ = Z_alpha W N (1 / 2) := rfl

/-- Appendix B (`app:twoway`): with `σ² = 1` and `α = 1/2`, the per-coordinate
contribution `I_{1/2,k}` equals `sgn(W_k) * 2 * D_KL(N(W_k/N_k, 1/N_k) ‖ N(0, 1/N_k))`. -/
theorem kl_I_twoway_coord_eq {W N : ℝ} (hN : 0 < N) :
    let v : ℝ≥0 := ⟨1 / N, by positivity⟩
    signedPow W (gamma (1 / 2)) / N ^ (gamma (1 / 2) - 1) =
      Real.sign W * 2 *
        (InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal 0 v)).toReal := by
  intro v
  have hv_pos : (0 : ℝ) < (v : ℝ) := by dsimp [v]; positivity
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hkl : (InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal 0 v)).toReal =
      W ^ 2 / (2 * N) := by
    rw [klDiv_gaussianReal_same_var (W / N) 0 v hv_ne, ENNReal.toReal_ofReal (by positivity)]
    dsimp [v]
    field_simp [hN.ne']
    ring
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  rw [hkl, hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  unfold signedPow
  rw [Real.rpow_two, sq_abs]
  field_simp [hN.ne']

/-! ## Section 11: Definition 1 Continuity, Monotonicity, and Regularity Trichotomy (Appendix B) -/

theorem signedPow_continuous {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : ℝ => signedPow x p) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t => signedPow t p) =ᶠ[𝓝 x] fun t => -((-t) ^ p) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => signedPow_neg ht
    refine ContinuousAt.congr_of_eventuallyEq ?_ hev
    exact ((continuous_neg.continuousAt.rpow_const
      (Or.inl (neg_pos.mpr hx).ne')).neg)
  · have hbound : ∀ t : ℝ, ‖signedPow t p‖ ≤ |t| ^ p := by
      intro t
      unfold signedPow
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
      have hs : |Real.sign t| ≤ 1 := by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · simp [Real.sign_of_neg ht]
        · simp [Real.sign_zero]
        · simp [Real.sign_of_pos ht]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg t) p) hs
    have htend : Tendsto (fun t : ℝ => |t| ^ p) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => |t| ^ p) :=
        continuous_abs.rpow_const (fun _ => Or.inr hp.le)
      simpa [Real.zero_rpow hp.ne'] using (hc.continuousAt (x := 0)).tendsto
    have hzero : Tendsto (fun t : ℝ => signedPow t p) (𝓝 0) (𝓝 0) :=
      squeeze_zero_norm hbound htend
    simpa [ContinuousAt, signedPow_zero_left hp] using hzero
  · have hev : (fun t => signedPow t p) =ᶠ[𝓝 x] fun t => t ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => signedPow_nonneg ht.le hp
    refine ContinuousAt.congr_of_eventuallyEq ?_ hev
    exact continuous_id.continuousAt.rpow_const (Or.inl hx.ne')

theorem Z_twoway_continuous {PA BF α : ℝ} (h1 : α < 1) :
    Continuous (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) := by
  unfold Z_twoway I_twoway
  have hg : 0 < gamma α := gamma_pos h1
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  have hI : Continuous (fun w : ℝ × ℝ =>
      signedPow w.1 (gamma α) / PA ^ (gamma α - 1) +
        signedPow w.2 (gamma α) / BF ^ (gamma α - 1)) := by
    refine ((signedPow_continuous hg).comp continuous_fst).div_const _ |>.add
      (((signedPow_continuous hg).comp continuous_snd).div_const _)
  exact (signedPow_continuous hinv).comp hI

theorem signedPow_strictMono {p : ℝ} (hp : 0 < p) : StrictMono (fun x : ℝ => signedPow x p) := by
  intro a b hab
  dsimp only
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [signedPow_neg ha, signedPow_neg hb, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (by linarith) (by linarith) hp
    · rw [signedPow_neg ha, signedPow_zero_left hp, neg_lt_zero]
      exact Real.rpow_pos_of_pos (by linarith) p
    · rw [signedPow_neg ha, signedPow_nonneg hb.le hp]
      have h1 : 0 < (-a) ^ p := Real.rpow_pos_of_pos (by linarith) p
      have h2 : 0 < b ^ p := Real.rpow_pos_of_pos hb p
      linarith
  · rw [signedPow_zero_left hp, signedPow_nonneg hab.le hp]
    exact Real.rpow_pos_of_pos hab p
  · rw [signedPow_nonneg ha.le hp, signedPow_nonneg (ha.trans hab).le hp]
    exact Real.rpow_lt_rpow ha.le hab hp

theorem Z_twoway_strictMono_left {PA BF α : ℝ} (hPA : 0 < PA) (hα : α < 1) (W_pitch : ℝ) :
    StrictMono (fun W_pos => Z_twoway W_pos PA W_pitch BF α) := by
  intro a b hab
  have hg : 0 < gamma α := gamma_pos hα
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  apply signedPow_strictMono hinv
  unfold I_twoway
  gcongr
  exact signedPow_strictMono hg hab

theorem Z_twoway_strictMono_right {PA BF α : ℝ} (hBF : 0 < BF) (hα : α < 1) (W_pos : ℝ) :
    StrictMono (fun W_pitch => Z_twoway W_pos PA W_pitch BF α) := by
  intro a b hab
  have hg : 0 < gamma α := gamma_pos hα
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  apply signedPow_strictMono hinv
  unfold I_twoway
  gcongr
  exact signedPow_strictMono hg hab

theorem Z_twoway_neg_secondary_strictMono_exposure {W₁ N₁ W₂ N₂ N₂' α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hW₂ : W₂ < 0) (hN₂ : 0 < N₂) (hNlt : N₂ < N₂') :
    Z_twoway W₁ N₁ W₂ N₂ α < Z_twoway W₁ N₁ W₂ N₂' α := by
  have hg : 0 < gamma α := gamma_pos h1
  have hg_sub : 0 < gamma α - 1 := by linarith [one_lt_gamma h0 h1]
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  apply signedPow_strictMono hinv
  unfold I_twoway
  rw [add_lt_add_iff_left, signedPow_neg hW₂, neg_div, neg_div, neg_lt_neg_iff]
  have hnum : 0 < (-W₂) ^ gamma α := Real.rpow_pos_of_pos (neg_pos.mpr hW₂) _
  have hden1 : 0 < N₂ ^ (gamma α - 1) := Real.rpow_pos_of_pos hN₂ _
  have hden2 : N₂ ^ (gamma α - 1) < N₂' ^ (gamma α - 1) :=
    Real.rpow_lt_rpow hN₂.le hNlt hg_sub
  exact div_lt_div_of_pos_left hnum hden1 hden2

/-- `signedPow t p` is `C¹` on `ℝ` for every `p > 1`, with derivative `p * |x|^(p - 1)`. -/
theorem signedPow_hasDerivAt {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => signedPow t p) (p * |x| ^ (p - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t => signedPow t p) =ᶠ[𝓝 x] fun t => -((-t) ^ p) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => signedPow_neg ht
    have hcomp : HasDerivAt (fun t : ℝ => -((-t) ^ p)) (-(p * (-x) ^ (p - 1) * (-1))) x := by
      have hd1 : HasDerivAt (fun t : ℝ => -t) (-1) x := by simpa using (hasDerivAt_id x).neg
      have hd2 : HasDerivAt (fun u : ℝ => u ^ p) (p * (-x) ^ (p - 1)) (-x) :=
        Real.hasDerivAt_rpow_const (Or.inr hp.le)
      exact (hd2.comp x hd1).neg
    have heq : -(p * (-x) ^ (p - 1) * (-1)) = p * |x| ^ (p - 1) := by
      rw [abs_of_neg hx]; ring
    rw [heq] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hp_pos : 0 < p := by linarith
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
    have hev : (fun t : ℝ => t⁻¹ • (signedPow (0 + t) p - signedPow 0 p)) =ᶠ[𝓝[≠] 0]
        fun t => |t| ^ (p - 1) := by
      refine eventually_nhdsWithin_of_forall fun t ht => ?_
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
      dsimp only
      rw [zero_add, signedPow_zero_left hp_pos, sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
      · rw [signedPow_neg ht_neg, abs_of_neg ht_neg]
        have hmt : 0 < -t := neg_pos.mpr ht_neg
        calc t⁻¹ * -((-t) ^ p)
            = (-t)⁻¹ * (-t) ^ p := by ring
          _ = (-t) ^ (-1 : ℝ) * (-t) ^ p := by rw [← Real.rpow_neg_one (-t)]
          _ = (-t) ^ (p - 1) := by rw [← Real.rpow_add hmt, add_comm, ← sub_eq_add_neg]
      · rw [signedPow_nonneg ht_pos.le hp_pos, abs_of_pos ht_pos]
        calc t⁻¹ * t ^ p
            = t ^ (-1 : ℝ) * t ^ p := by rw [← Real.rpow_neg_one t]
          _ = t ^ (p - 1) := by rw [← Real.rpow_add ht_pos, add_comm, ← sub_eq_add_neg]
    have htend : Tendsto (fun t : ℝ => |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 (p * |0| ^ (p - 1))) := by
      have hc : Continuous (fun t : ℝ => |t| ^ (p - 1)) :=
        continuous_abs.rpow_const (fun _ => Or.inr hp1_pos.le)
      have h0 : p * |0| ^ (p - 1) = 0 := by simp [Real.zero_rpow hp1_pos.ne']
      simpa [h0, Real.zero_rpow hp1_pos.ne'] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' hev.symm
  · have hev : (fun t => signedPow t p) =ᶠ[𝓝 x] fun t => t ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => signedPow_nonneg ht.le (by linarith)
    have hd : HasDerivAt (fun t : ℝ => t ^ p) (p * |x| ^ (p - 1)) x := by
      simpa [abs_of_pos hx] using Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
    exact hd.congr_of_eventuallyEq hev

theorem signedPow_contDiff_one {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun t : ℝ => signedPow t p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (signedPow_hasDerivAt hp x).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ => signedPow t p) = fun x => p * |x| ^ (p - 1) := by
    ext x; exact (signedPow_hasDerivAt hp x).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le)))

/-- Appendix B regularity trichotomy (part 1): for `1 < p ≤ 2` (i.e., `α ∈ (0, 1/2]`),
the derivative `x ↦ p * |x|^(p - 1)` is NOT differentiable at `x = 0`
(jump discontinuity in the second derivative at `p = 2` / `α = 1/2`; divergence as `x → 0`
for `1 < p < 2` / `α < 1/2`). -/
theorem signedPow_deriv_not_differentiableAt_zero_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ¬ DifferentiableAt ℝ (fun x : ℝ => p * |x| ^ (p - 1)) 0 := by
  intro hd
  have htend := hd.hasDerivAt.tendsto_slope
  set y := deriv (fun x : ℝ => p * |x| ^ (p - 1)) 0
  have hp1_pos : (0 : ℝ) < p - 1 := sub_pos.mpr hp1
  have hsl_pos : ∀ t : ℝ, 0 < t →
      slope (fun x : ℝ => p * |x| ^ (p - 1)) 0 t = p * t ^ (p - 2) := by
    intro t ht
    rw [slope, sub_zero, vsub_eq_sub, abs_zero, Real.zero_rpow hp1_pos.ne', mul_zero, sub_zero,
        smul_eq_mul, abs_of_pos ht]
    calc t⁻¹ * (p * t ^ (p - 1))
        = p * (t ^ (-1 : ℝ) * t ^ (p - 1)) := by rw [← Real.rpow_neg_one t]; ring
      _ = p * t ^ (p - 2) := by
          rw [← Real.rpow_add ht, show (-1 : ℝ) + (p - 1) = p - 2 by ring]
  have hsl_neg : ∀ t : ℝ, t < 0 →
      slope (fun x : ℝ => p * |x| ^ (p - 1)) 0 t = -p * (-t) ^ (p - 2) := by
    intro t ht
    have hmt : 0 < -t := neg_pos.mpr ht
    rw [slope, sub_zero, vsub_eq_sub, abs_zero, Real.zero_rpow hp1_pos.ne', mul_zero, sub_zero,
        smul_eq_mul, abs_of_neg ht]
    calc t⁻¹ * (p * (-t) ^ (p - 1))
        = -p * ((-t) ^ (-1 : ℝ) * (-t) ^ (p - 1)) := by
            rw [show t⁻¹ = -(-t)⁻¹ by rw [inv_neg, neg_neg], ← Real.rpow_neg_one (-t)]; ring
      _ = -p * (-t) ^ (p - 2) := by
          rw [← Real.rpow_add hmt, show (-1 : ℝ) + (p - 1) = p - 2 by ring]
  rcases lt_or_eq_of_le hp2 with hlt | rfl
  · have hgt_tend : Tendsto (fun t : ℝ => t ^ (-(2 - p))) (𝓝[>] 0) (𝓝 (y / p)) := by
      have hp_ne : p ≠ 0 := (by linarith : (0 : ℝ) < p).ne'
      have hscale : Tendsto (fun t : ℝ => p⁻¹ * slope (fun x : ℝ => p * |x| ^ (p - 1)) 0 t)
          (𝓝[≠] 0) (𝓝 (p⁻¹ * y)) := (htend.const_mul p⁻¹)
      have hgt : Tendsto (fun t : ℝ => p⁻¹ * slope (fun x : ℝ => p * |x| ^ (p - 1)) 0 t)
          (𝓝[>] 0) (𝓝 (p⁻¹ * y)) :=
        hscale.mono_left (nhdsWithin_mono 0 fun t ht => (lt_of_lt_of_le ht le_rfl).ne')
      have hev : (fun t : ℝ => p⁻¹ * slope (fun x : ℝ => p * |x| ^ (p - 1)) 0 t) =ᶠ[𝓝[>] 0]
          fun t => t ^ (-(2 - p)) := by
        refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
        dsimp only
        rw [hsl_pos t ht, show p⁻¹ * (p * t ^ (p - 2)) = t ^ (p - 2) by field_simp [hp_ne]]
        congr 1; ring
      simpa [div_eq_inv_mul] using hgt.congr' hev
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_rpow_neg_nhdsGT_zero (by linarith : -(2 - p) < 0)) (y / p) hgt_tend
  · have hpos_lim : y = 2 := by
      have hgt := htend.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')
      have hev : slope (fun x : ℝ => 2 * |x| ^ (2 - 1 : ℝ)) 0 =ᶠ[𝓝[>] 0] fun _ => (2 : ℝ) := by
        refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
        rw [hsl_pos t ht, sub_self, Real.rpow_zero, mul_one]
      have h2 : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 y) := hgt.congr' hev
      exact tendsto_nhds_unique h2 tendsto_const_nhds
    have hneg_lim : y = -2 := by
      have hlt_w := htend.mono_left (nhdsWithin_mono 0 fun t (ht : t < 0) => ht.ne)
      have hev : slope (fun x : ℝ => 2 * |x| ^ (2 - 1 : ℝ)) 0 =ᶠ[𝓝[<] 0] fun _ => (-2 : ℝ) := by
        refine eventually_nhdsWithin_of_forall fun t (ht : t < 0) => ?_
        rw [hsl_neg t ht, sub_self, Real.rpow_zero, mul_one]
      have hm2 : Tendsto (fun _ : ℝ => (-2 : ℝ)) (𝓝[<] 0) (𝓝 y) := hlt_w.congr' hev
      exact tendsto_nhds_unique hm2 tendsto_const_nhds
    linarith

/-- Appendix B regularity trichotomy (part 2): for `p > 2` (i.e., `α ∈ (1/2, 1)`),
the derivative `x ↦ p * |x|^(p - 1)` IS everywhere continuously differentiable (`C²` overall)
with second derivative `p * (p - 1) * signedPow x (p - 2)`, which equals `0` at `x = 0`. -/
theorem signedPow_deriv_hasDerivAt_of_two_lt {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p * |t| ^ (p - 1)) (p * (p - 1) * signedPow x (p - 2)) x := by
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < p - 1 := by linarith
  have hp2_pos : (0 : ℝ) < p - 2 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => p * |t| ^ (p - 1)) =ᶠ[𝓝 x] fun t => p * (-t) ^ (p - 1) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => by dsimp only; rw [abs_of_neg ht]
    have hd1 : HasDerivAt (fun t : ℝ => -t) (-1) x := by simpa using (hasDerivAt_id x).neg
    have hd2 : HasDerivAt (fun u : ℝ => u ^ (p - 1)) ((p - 1) * (-x) ^ (p - 1 - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hx).ne')
    have hcomp := (hd2.comp x hd1).const_mul p
    have heq : p * ((p - 1) * (-x) ^ (p - 1 - 1) * (-1)) =
        p * (p - 1) * signedPow x (p - 2) := by
      rw [signedPow_neg hx, show p - 1 - 1 = p - 2 by ring]
      ring
    rw [heq] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, signedPow_zero_left hp2_pos, mul_zero]
    have hnorm : ∀ t : ℝ, t ≠ 0 →
        ‖t⁻¹ • (p * |0 + t| ^ (p - 1) - p * |0| ^ (p - 1))‖ ≤ p * |t| ^ (p - 2) := by
      intro t ht
      rw [zero_add, abs_zero, Real.zero_rpow hp1_pos.ne', mul_zero, sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_of_pos hp_pos,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      have hpos : 0 < |t| := abs_pos.mpr ht
      have hpow : |t|⁻¹ * (p * |t| ^ (p - 1)) = p * |t| ^ (p - 2) := by
        calc |t|⁻¹ * (p * |t| ^ (p - 1))
            = p * (|t| ^ (p - 1) / |t| ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = p * |t| ^ (p - 2) := by rw [← Real.rpow_sub hpos, show p - 1 - 1 = p - 2 by ring]
      exact hpow.le
    have htend : Tendsto (fun t : ℝ => p * |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => p * |t| ^ (p - 2)) :=
        continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hp2_pos.le))
      simpa [Real.zero_rpow hp2_pos.ne'] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    refine eventually_nhdsWithin_of_forall fun t ht => ?_
    exact hnorm t (by simpa using ht)
  · have hev : (fun t : ℝ => p * |t| ^ (p - 1)) =ᶠ[𝓝 x] fun t => p * t ^ (p - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by dsimp only; rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ => t ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hcomp := hd.const_mul p
    have heq : p * ((p - 1) * x ^ (p - 1 - 1)) = p * (p - 1) * signedPow x (p - 2) := by
      rw [signedPow_nonneg hx.le hp2_pos, show p - 1 - 1 = p - 2 by ring]
      ring
    rw [heq] at hcomp
    exact hcomp.congr_of_eventuallyEq hev

theorem signedPow_contDiff_two_of_two_lt {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (fun t : ℝ => signedPow t p) := by
  have hp1 : 1 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  simp only [WithTop.one_ne_top, IsEmpty.forall_iff, true_and]
  refine ⟨fun x => (signedPow_hasDerivAt hp1 x).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ => signedPow t p) = fun x => p * |x| ^ (p - 1) := by
    ext x; exact (signedPow_hasDerivAt hp1 x).deriv
  rw [hderiv, contDiff_one_iff_deriv]
  refine ⟨fun x => (signedPow_deriv_hasDerivAt_of_two_lt hp x).differentiableAt, ?_⟩
  have hderiv2 : deriv (fun x : ℝ => p * |x| ^ (p - 1)) =
      fun x => p * (p - 1) * signedPow x (p - 2) := by
    ext x; exact (signedPow_deriv_hasDerivAt_of_two_lt hp x).deriv
  rw [hderiv2]
  exact continuous_const.mul (signedPow_continuous hp2)

private lemma signedPow_hasDerivAt_of_ne_zero {u p : ℝ} (hu : u ≠ 0) (hp : 0 < p) :
    HasDerivAt (fun t : ℝ => signedPow t p) (p * |u| ^ (p - 1)) u := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · have hev : (fun t => signedPow t p) =ᶠ[𝓝 u] fun t => -((-t) ^ p) :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun t ht => signedPow_neg ht
    have hd1 : HasDerivAt (fun t : ℝ => -t) (-1) u := by simpa using (hasDerivAt_id u).neg
    have hd2 : HasDerivAt (fun t : ℝ => t ^ p) (p * (-u) ^ (p - 1)) (-u) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hneg).ne')
    have hc := (hd2.comp u hd1).neg
    have heq : -(p * (-u) ^ (p - 1) * (-1)) = p * |u| ^ (p - 1) := by
      rw [abs_of_neg hneg]; ring
    rw [heq] at hc
    exact hc.congr_of_eventuallyEq hev
  · have hev : (fun t => signedPow t p) =ᶠ[𝓝 u] fun t => t ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun t ht => signedPow_nonneg ht.le hp
    have hd : HasDerivAt (fun t : ℝ => t ^ p) (p * |u| ^ (p - 1)) u := by
      refine (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).congr_deriv ?_
      rw [abs_of_pos hpos]
    exact hd.congr_of_eventuallyEq hev

/-- Partial derivative of `Z_{α,2D}` with respect to `W_pos` away from `I_twoway = 0`:
`∂Z_{α,2D}/∂W_pos = (|W_pos| / PA)^(γ - 1) * |Z_{α,2D}|^(1 - γ)`. -/
theorem Z_twoway_hasDerivAt_W1 {W_pos PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hPA : 0 < PA)
    (hI : I_twoway W_pos PA W_pitch BF α ≠ 0) :
    HasDerivAt (fun w => Z_twoway w PA W_pitch BF α)
      ((|W_pos| / PA) ^ (gamma α - 1) * |Z_twoway W_pos PA W_pitch BF α| ^ (1 - gamma α))
      W_pos := by
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hg_pos : 0 < gamma α := by linarith
  let I := I_twoway W_pos PA W_pitch BF α
  have hI_deriv : HasDerivAt (fun w => I_twoway w PA W_pitch BF α)
      (gamma α * |W_pos| ^ (gamma α - 1) / PA ^ (gamma α - 1)) W_pos := by
    unfold I_twoway
    exact ((signedPow_hasDerivAt hg1 W_pos).div_const _).add_const _
  have hpow_outer :
      HasDerivAt (fun u : ℝ => signedPow u (1 / gamma α))
        ((1 / gamma α) * |I| ^ (1 / gamma α - 1)) I :=
    signedPow_hasDerivAt_of_ne_zero hI (one_div_pos.mpr hg_pos)
  have hcomp := hpow_outer.comp W_pos hI_deriv
  change HasDerivAt (fun w => Z_twoway w PA W_pitch BF α) _ W_pos at hcomp
  convert hcomp using 1
  have habs_Z : |Z_twoway W_pos PA W_pitch BF α| = |I| ^ (1 / gamma α) := by
    unfold Z_twoway
    change |Real.sign I * |I| ^ (1 / gamma α)| = |I| ^ (1 / gamma α)
    have hIabs : 0 ≤ |I| := abs_nonneg I
    have hs : |Real.sign I| = 1 := by
      rcases lt_or_gt_of_ne hI with hIneg | hIpos
      · rw [Real.sign_of_neg hIneg]; norm_num
      · rw [Real.sign_of_pos hIpos]; norm_num
    rw [abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg hIabs _)]
  rw [habs_Z, ← Real.rpow_mul (abs_nonneg I), Real.div_rpow (abs_nonneg W_pos) hPA.le]
  have hexp : (1 / gamma α) * (1 - gamma α) = 1 / gamma α - 1 := by
    field_simp [hg_pos.ne']
  rw [hexp]
  field_simp [hg_pos.ne']

/-- Appendix B (`app:twoway`): symmetric partial derivative of `Z_{α,2D}` with respect
to `W_pitch` away from the cancellation locus `I_twoway = 0`. -/
theorem Z_twoway_hasDerivAt_W2 {W_pos PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hBF : 0 < BF)
    (hI : I_twoway W_pos PA W_pitch BF α ≠ 0) :
    HasDerivAt (fun w => Z_twoway W_pos PA w BF α)
      ((|W_pitch| / BF) ^ (gamma α - 1) * |Z_twoway W_pos PA W_pitch BF α| ^ (1 - gamma α))
      W_pitch := by
  have hcomm_I : I_twoway W_pitch BF W_pos PA α = I_twoway W_pos PA W_pitch BF α := by
    unfold I_twoway; exact add_comm _ _
  have hI' : I_twoway W_pitch BF W_pos PA α ≠ 0 := by rwa [hcomm_I]
  have hd := Z_twoway_hasDerivAt_W1 h0 h1 hBF hI'
  have hcomm_fun : (fun w => Z_twoway W_pos PA w BF α) = (fun w => Z_twoway w BF W_pos PA α) := by
    ext w; unfold Z_twoway I_twoway; rw [add_comm]
  rw [hcomm_fun]
  simpa only [show Z_twoway W_pitch BF W_pos PA α = Z_twoway W_pos PA W_pitch BF α by
    unfold Z_twoway I_twoway; rw [add_comm]] using hd

/-- Helper for Appendix B: `signedPow · p` is smooth (`C^n` for any `n`) away from `0`. -/
theorem signedPow_contDiffAt_of_ne_zero {p x : ℝ} {n : WithTop ℕ∞} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun u : ℝ => signedPow u p) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun u : ℝ => signedPow u p) =ᶠ[𝓝 x] fun u => -((-u) ^ p) :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun u hu => signedPow_neg hu
    have hcd : ContDiffAt ℝ n (fun u : ℝ => -((-u) ^ p)) x :=
      ((Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hneg).ne').comp x contDiffAt_id.neg).neg
    exact hcd.congr_of_eventuallyEq hev
  · have hev : (fun u : ℝ => signedPow u p) =ᶠ[𝓝 x] fun u => u ^ p := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun u hu => ?_
      dsimp only
      unfold signedPow
      rw [Real.sign_of_pos hu, one_mul, abs_of_pos hu]
    exact (Real.contDiffAt_rpow_const_of_ne hpos.ne').congr_of_eventuallyEq hev

/-- Appendix B (`app:twoway`): for `α ∈ (0, 1)`, `Z_{α,2D}` is jointly `C^1` on `ℝ²`
away from the cancellation locus `I_twoway = 0`. -/
theorem Z_twoway_contDiffAt_one {W_pos PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hI : I_twoway W_pos PA W_pitch BF α ≠ 0) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (W_pos, W_pitch) := by
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hI_cd : ContDiff ℝ 1 (fun w : ℝ × ℝ => I_twoway w.1 PA w.2 BF α) := by
    unfold I_twoway
    exact (((signedPow_contDiff_one hg1).comp contDiff_fst).div_const _).add
      (((signedPow_contDiff_one hg1).comp contDiff_snd).div_const _)
  exact (signedPow_contDiffAt_of_ne_zero hI).comp (W_pos, W_pitch) hI_cd.contDiffAt

/-- Appendix B (`app:twoway`): explicit joint Fréchet derivative of `Z_{α,2D}` on `ℝ²`
away from the cancellation locus `I_twoway = 0`. -/
theorem Z_twoway_hasFDerivAt {W_pos PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hPA : 0 < PA) (hBF : 0 < BF)
    (hI : I_twoway W_pos PA W_pitch BF α ≠ 0) :
    HasFDerivAt (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α)
      (((|W_pos| / PA) ^ (gamma α - 1) * |Z_twoway W_pos PA W_pitch BF α| ^ (1 - gamma α)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((|W_pitch| / BF) ^ (gamma α - 1) * |Z_twoway W_pos PA W_pitch BF α| ^ (1 - gamma α)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ)
      (W_pos, W_pitch) := by
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hg_pos : 0 < gamma α := by linarith
  let I := I_twoway W_pos PA W_pitch BF α
  have hI1 : HasFDerivAt (fun w : ℝ × ℝ => signedPow w.1 (gamma α) / PA ^ (gamma α - 1))
      ((gamma α * |W_pos| ^ (gamma α - 1) / PA ^ (gamma α - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (W_pos, W_pitch) := by
    simpa [Function.comp_def] using
      ((signedPow_hasDerivAt hg1 W_pos).div_const (PA ^ (gamma α - 1))).comp_hasFDerivAt
        (W_pos, W_pitch) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (W_pos, W_pitch)))
  have hI2 : HasFDerivAt (fun w : ℝ × ℝ => signedPow w.2 (gamma α) / BF ^ (gamma α - 1))
      ((gamma α * |W_pitch| ^ (gamma α - 1) / BF ^ (gamma α - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (W_pos, W_pitch) := by
    simpa [Function.comp_def] using
      ((signedPow_hasDerivAt hg1 W_pitch).div_const (BF ^ (gamma α - 1))).comp_hasFDerivAt
        (W_pos, W_pitch) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (W_pos, W_pitch)))
  have hI_fd : HasFDerivAt (fun w : ℝ × ℝ => I_twoway w.1 PA w.2 BF α)
      ((gamma α * |W_pos| ^ (gamma α - 1) / PA ^ (gamma α - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (gamma α * |W_pitch| ^ (gamma α - 1) / BF ^ (gamma α - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (W_pos, W_pitch) := hI1.add hI2
  have houter : HasDerivAt (fun u : ℝ => signedPow u (1 / gamma α))
      ((1 / gamma α) * |I| ^ (1 / gamma α - 1)) I :=
    signedPow_hasDerivAt_of_ne_zero hI (one_div_pos.mpr hg_pos)
  have hcomp := houter.comp_hasFDerivAt (W_pos, W_pitch) hI_fd
  change HasFDerivAt (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) _ (W_pos, W_pitch) at hcomp
  convert hcomp using 1
  have habs_Z : |Z_twoway W_pos PA W_pitch BF α| = |I| ^ (1 / gamma α) := by
    unfold Z_twoway
    change |Real.sign I * |I| ^ (1 / gamma α)| = |I| ^ (1 / gamma α)
    have hIabs : 0 ≤ |I| := abs_nonneg I
    have hs : |Real.sign I| = 1 := by
      rcases lt_or_gt_of_ne hI with hIneg | hIpos
      · rw [Real.sign_of_neg hIneg]; norm_num
      · rw [Real.sign_of_pos hIpos]; norm_num
    rw [abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg hIabs _)]
  have hexp : (1 / gamma α) * (1 - gamma α) = 1 / gamma α - 1 := by field_simp [hg_pos.ne']
  rw [habs_Z, ← Real.rpow_mul (abs_nonneg I), hexp,
      Real.div_rpow (abs_nonneg W_pos) hPA.le, Real.div_rpow (abs_nonneg W_pitch) hBF.le]
  ext <;> simp <;> field_simp [hg_pos.ne']

/-- Appendix B (`app:twoway`): for `α ∈ (1/2, 1)` (where `γ > 2`), `Z_{α,2D}` is jointly
`C^2` on `ℝ²` away from the cancellation locus `I_twoway = 0`. -/
theorem Z_twoway_contDiffAt_two {W_pos PA W_pitch BF α : ℝ}
    (hhalf : 1 / 2 < α) (h1 : α < 1) (hI : I_twoway W_pos PA W_pitch BF α ≠ 0) :
    ContDiffAt ℝ 2 (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (W_pos, W_pitch) := by
  have hg2 : 2 < gamma α := by
    unfold gamma
    rw [lt_div_iff₀ (sub_pos.mpr h1)]
    linarith
  have hI_cd : ContDiff ℝ 2 (fun w : ℝ × ℝ => I_twoway w.1 PA w.2 BF α) := by
    unfold I_twoway
    exact (((signedPow_contDiff_two_of_two_lt hg2).comp contDiff_fst).div_const _).add
      (((signedPow_contDiff_two_of_two_lt hg2).comp contDiff_snd).div_const _)
  exact (signedPow_contDiffAt_of_ne_zero hI).comp (W_pos, W_pitch) hI_cd.contDiffAt

/-- Appendix B (`app:twoway`): at `α = 0`, `Z_{0,2D}` is linear and `C^∞` everywhere. -/
theorem Z_twoway_alpha_zero_contDiff (PA BF : ℝ) :
    ContDiff ℝ ⊤ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF 0) := by
  have heq : (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF 0) = fun w => w.1 + w.2 := by
    ext w; exact twoway_alpha_zero w.1 PA w.2 BF
  rw [heq]
  exact contDiff_fst.add contDiff_snd

/-- Appendix B (`app:twoway`): for `α ∈ (0, 1/2]` and `W_pitch ≠ 0` (so `I_twoway ≠ 0`),
the first partial derivative of `Z_{α,2D}` in `W_pos` is NOT differentiable at `W_pos = 0`,
and therefore `Z_{α,2D}` is NOT `C^2` at `(0, W_pitch)`. -/
theorem Z_twoway_not_twice_diff_at_W1_zero {PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (hhalf : α ≤ 1 / 2) (hPA : 0 < PA) (hBF : 0 < BF) (hW₂ : W_pitch ≠ 0) :
    ¬ DifferentiableAt ℝ (deriv (fun w => Z_twoway w PA W_pitch BF α)) 0 ∧
    ¬ ContDiffAt ℝ 2 (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (0, W_pitch) := by
  have h1 : α < 1 := by linarith
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hg_pos : 0 < gamma α := by linarith
  have hg2 : gamma α ≤ 2 := by
    unfold gamma
    rw [div_le_iff₀ (sub_pos.mpr h1)]
    linarith
  let g : ℝ → ℝ := fun w => Z_twoway w PA W_pitch BF α
  have hI0 : I_twoway 0 PA W_pitch BF α ≠ 0 := by
    unfold I_twoway signedPow
    rw [Real.sign_zero, zero_mul, zero_div, zero_add]
    have hBFpow : BF ^ (gamma α - 1) ≠ 0 := (Real.rpow_pos_of_pos hBF _).ne'
    have hs : Real.sign W_pitch ≠ 0 := by
      rcases lt_or_gt_of_ne hW₂ with hneg | hpos
      · rw [Real.sign_of_neg hneg]; norm_num
      · rw [Real.sign_of_pos hpos]; norm_num
    have habs : |W_pitch| ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hW₂) _).ne'
    exact div_ne_zero (mul_ne_zero hs habs) hBFpow
  have hI_cont : Continuous (fun w : ℝ => I_twoway w PA W_pitch BF α) := by
    unfold I_twoway
    exact ((signedPow_continuous hg_pos).div_const _).add continuous_const
  have hev_I_ne : ∀ᶠ w in 𝓝 (0 : ℝ), I_twoway w PA W_pitch BF α ≠ 0 :=
    hI_cont.continuousAt.eventually_ne hI0
  have hg_deriv : ∀ᶠ w in 𝓝 (0 : ℝ),
      deriv g w = (|w| / PA) ^ (gamma α - 1) * |g w| ^ (1 - gamma α) := by
    filter_upwards [hev_I_ne] with w hw
    exact (Z_twoway_hasDerivAt_W1 h0 h1 hPA hw).deriv
  have hg0_ne : g 0 ≠ 0 := by
    dsimp [g]; unfold Z_twoway signedPow
    have hs : Real.sign (I_twoway 0 PA W_pitch BF α) ≠ 0 := by
      rcases lt_or_gt_of_ne hI0 with hneg | hpos
      · rw [Real.sign_of_neg hneg]; norm_num
      · rw [Real.sign_of_pos hpos]; norm_num
    exact mul_ne_zero hs (Real.rpow_pos_of_pos (abs_pos.mpr hI0) _).ne'
  have hg_diff0 : DifferentiableAt ℝ g 0 := (Z_twoway_hasDerivAt_W1 h0 h1 hPA hI0).differentiableAt
  let A : ℝ → ℝ := fun w => PA ^ (1 - gamma α) * |g w| ^ (1 - gamma α)
  have hA0_ne : A 0 ≠ 0 := by
    dsimp [A]
    exact mul_ne_zero (Real.rpow_pos_of_pos hPA _).ne'
      (Real.rpow_pos_of_pos (abs_pos.mpr hg0_ne) _).ne'
  have hA_diff : DifferentiableAt ℝ A 0 := by
    have hpow_abs : DifferentiableAt ℝ (fun w => |g w| ^ (1 - gamma α)) 0 := by
      rcases lt_or_gt_of_ne hg0_ne with hneg | hpos
      · have hev : (fun w => |g w| ^ (1 - gamma α)) =ᶠ[𝓝 (0 : ℝ)]
            fun w => (-g w) ^ (1 - gamma α) := by
          filter_upwards [hg_diff0.continuousAt.eventually (Iio_mem_nhds hneg)] with w hw
          rw [abs_of_neg hw]
        have hd : HasDerivAt (fun w => (-g w) ^ (1 - gamma α)) _ 0 :=
          (hg_diff0.hasDerivAt.neg).rpow_const (Or.inl (neg_pos.mpr hneg).ne')
        exact hd.differentiableAt.congr_of_eventuallyEq hev
      · have hev : (fun w => |g w| ^ (1 - gamma α)) =ᶠ[𝓝 (0 : ℝ)]
            fun w => (g w) ^ (1 - gamma α) := by
          filter_upwards [hg_diff0.continuousAt.eventually (Ioi_mem_nhds hpos)] with w hw
          rw [abs_of_pos hw]
        have hd : HasDerivAt (fun w => (g w) ^ (1 - gamma α)) _ 0 :=
          hg_diff0.hasDerivAt.rpow_const (Or.inl hpos.ne')
        exact hd.differentiableAt.congr_of_eventuallyEq hev
    exact hpow_abs.const_mul (PA ^ (1 - gamma α))
  have hnot : ¬ DifferentiableAt ℝ (deriv g) 0 := by
    intro hdiff
    have hquot : DifferentiableAt ℝ (fun w => gamma α * (deriv g w / A w)) 0 :=
      (hdiff.div hA_diff hA0_ne).const_mul (gamma α)
    have hev_eq : (fun w => gamma α * (deriv g w / A w)) =ᶠ[𝓝 (0 : ℝ)]
        fun w => gamma α * |w| ^ (gamma α - 1) := by
      filter_upwards [hg_deriv, hev_I_ne] with w hdg hIw
      have hgw_ne : g w ≠ 0 := by
        dsimp [g]; unfold Z_twoway signedPow
        rcases lt_or_gt_of_ne hIw with hneg | hpos
        · exact mul_ne_zero (by rw [Real.sign_of_neg hneg]; norm_num)
            (Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) _).ne'
        · exact mul_ne_zero (by rw [Real.sign_of_pos hpos]; norm_num)
            (Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') _).ne'
      have hAw_ne : A w ≠ 0 := by
        dsimp [A]
        exact mul_ne_zero (Real.rpow_pos_of_pos hPA _).ne'
          (Real.rpow_pos_of_pos (abs_pos.mpr hgw_ne) _).ne'
      have hPA_inv : (PA ^ (gamma α - 1))⁻¹ = PA ^ (1 - gamma α) := by
        rw [← Real.rpow_neg hPA.le]; congr 1; ring
      have hdg' : deriv g w = |w| ^ (gamma α - 1) * A w := by
        rw [hdg, Real.div_rpow (abs_nonneg w) hPA.le, div_eq_mul_inv, hPA_inv]
        dsimp [A]; ring
      rw [hdg', mul_div_cancel_right₀ _ hAw_ne]
    exact signedPow_deriv_not_differentiableAt_zero_of_le_two hg1 hg2
      (hquot.congr_of_eventuallyEq hev_eq.symm)
  refine ⟨hnot, fun hcd => ?_⟩
  have hg2_cd : ContDiffAt ℝ 2 g 0 := hcd.comp 0 (contDiff_prodMk_left W_pitch).contDiffAt
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ g) 0 := hg2_cd.fderiv_right_succ.differentiableAt_one
  have hderiv_diff : DifferentiableAt ℝ (deriv g) 0 := by
    simpa only [← fderiv_deriv] using hfderiv.clm_apply (differentiableAt_const (1 : ℝ))
  exact hnot hderiv_diff

/-- Appendix B (`app:twoway`): symmetric non-`C^2` statement at `W_pitch = 0` when
`W_pos ≠ 0` and `α ∈ (0, 1/2]`. -/
theorem Z_twoway_not_twice_diff_at_W2_zero {W_pos PA BF α : ℝ}
    (h0 : 0 < α) (hhalf : α ≤ 1 / 2) (hPA : 0 < PA) (hBF : 0 < BF) (hW₁ : W_pos ≠ 0) :
    ¬ DifferentiableAt ℝ (deriv (fun w => Z_twoway W_pos PA w BF α)) 0 ∧
    ¬ ContDiffAt ℝ 2 (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (W_pos, 0) := by
  obtain ⟨h1, h2⟩ := Z_twoway_not_twice_diff_at_W1_zero h0 hhalf hBF hPA hW₁
  have hcomm_fun : (fun w => Z_twoway W_pos PA w BF α) = (fun w => Z_twoway w BF W_pos PA α) := by
    ext w; unfold Z_twoway I_twoway; rw [add_comm]
  refine ⟨?_, fun hcd => h2 ?_⟩
  · simpa only [hcomm_fun] using h1
  · have hswap : (fun w : ℝ × ℝ => Z_twoway w.1 BF w.2 PA α) =
        (fun w : ℝ × ℝ => Z_twoway w.2 PA w.1 BF α) := by
      ext w; unfold Z_twoway I_twoway; rw [add_comm]
    rw [hswap]
    exact hcd.comp (0, W_pos) (contDiff_snd.prodMk contDiff_fst).contDiffAt

/-- Appendix B (`app:twoway`): for `α ∈ (0, 1)`, `Z_{α,2D}` is not Fréchet differentiable
at `(0, 0)`. -/
theorem Z_twoway_not_differentiableAt_origin {PA BF α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hPA : 0 < PA) (hBF : 0 < BF) :
    ¬ DifferentiableAt ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (0, 0) := by
  intro hdiff
  set f : ℝ × ℝ → ℝ := fun w => Z_twoway w.1 PA w.2 BF α
  obtain ⟨L, hL⟩ := hdiff
  have hL1 : L (1, 0) = 1 / PA ^ α := by
    have hpath : HasDerivAt (fun t : ℝ => f (t, 0)) (L (1, 0)) 0 := by
      have hp : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ))
      simpa [Function.comp_def] using hL.comp_hasDerivAt_of_eq 0 hp rfl
    have heq : (fun t : ℝ => f (t, 0)) = fun t : ℝ => (1 / PA ^ α) * t := by
      ext t; dsimp [f]; rw [twoway_single_role_right hPA h1]; unfold Z_alpha; ring
    rw [heq] at hpath
    have hpath2 : HasDerivAt (fun t : ℝ => (1 / PA ^ α) * t) (1 / PA ^ α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / PA ^ α)
    exact hpath.unique hpath2
  have hL2 : L (0, 1) = 1 / BF ^ α := by
    have hpath : HasDerivAt (fun t : ℝ => f (0, t)) (L (0, 1)) 0 := by
      have hp : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (0, 1) 0 :=
        (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)
      simpa [Function.comp_def] using hL.comp_hasDerivAt_of_eq 0 hp rfl
    have heq : (fun t : ℝ => f (0, t)) = fun t : ℝ => (1 / BF ^ α) * t := by
      ext t; dsimp [f]; rw [twoway_single_role_left hBF h1]; unfold Z_alpha; ring
    rw [heq] at hpath
    have hpath2 : HasDerivAt (fun t : ℝ => (1 / BF ^ α) * t) (1 / BF ^ α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / BF ^ α)
    exact hpath.unique hpath2
  have hdiag : HasDerivAt (fun t : ℝ => f (t * PA, t * BF)) (L (PA, BF)) 0 := by
    have hp : HasDerivAt (fun t : ℝ => (t * PA, t * BF)) (PA, BF) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const PA).prodMk ((hasDerivAt_id (0 : ℝ)).mul_const BF)
    simpa [Function.comp_def] using hL.comp_hasDerivAt_of_eq 0 hp (by simp)
  have hdiag_eq : (fun t : ℝ => f (t * PA, t * BF)) = fun t : ℝ => (PA + BF) ^ (1 - α) * t := by
    ext t
    dsimp [f]
    have hg : 0 < gamma α := gamma_pos h1
    have hI : I_twoway (t * PA) PA (t * BF) BF α = signedPow t (gamma α) * (PA + BF) := by
      unfold I_twoway
      rw [mul_comm t PA, mul_comm t BF, signedPow_mul_pos hPA, signedPow_mul_pos hBF]
      have hPA_div : PA ^ gamma α / PA ^ (gamma α - 1) = PA := by
        rw [Real.rpow_sub hPA, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hPA _).ne']
      have hBF_div : BF ^ gamma α / BF ^ (gamma α - 1) = BF := by
        rw [Real.rpow_sub hBF, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hBF _).ne']
      calc PA ^ gamma α * signedPow t (gamma α) / PA ^ (gamma α - 1) +
            BF ^ gamma α * signedPow t (gamma α) / BF ^ (gamma α - 1)
          = (PA ^ gamma α / PA ^ (gamma α - 1)) * signedPow t (gamma α) +
            (BF ^ gamma α / BF ^ (gamma α - 1)) * signedPow t (gamma α) := by ring
        _ = signedPow t (gamma α) * (PA + BF) := by rw [hPA_div, hBF_div]; ring
    unfold Z_twoway
    rw [hI, mul_comm (signedPow t (gamma α)) (PA + BF), signedPow_mul_pos (add_pos hPA hBF),
        one_div_gamma]
    have hsp : signedPow (signedPow t (gamma α)) (1 - α) = t := by
      rw [← one_div_gamma]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [signedPow_neg ht]
        have hneg : -((-t) ^ gamma α) < 0 := by linarith [Real.rpow_pos_of_pos (neg_pos.mpr ht) (gamma α)]
        rw [signedPow_neg hneg, neg_neg, ← Real.rpow_mul (neg_pos.mpr ht).le,
            mul_one_div_cancel hg.ne', Real.rpow_one]
        ring
      · rw [signedPow_zero_left hg, signedPow_zero_left (one_div_pos.mpr hg)]
      · rw [signedPow_nonneg ht.le hg, signedPow_nonneg (Real.rpow_nonneg ht.le _) (one_div_pos.mpr hg),
            ← Real.rpow_mul ht.le, mul_one_div_cancel hg.ne', Real.rpow_one]
    rw [hsp]
  rw [hdiag_eq] at hdiag
  have hdiag2 : HasDerivAt (fun t : ℝ => (PA + BF) ^ (1 - α) * t) ((PA + BF) ^ (1 - α)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((PA + BF) ^ (1 - α))
  have hL_sum : L (PA, BF) = PA ^ (1 - α) + BF ^ (1 - α) := by
    have hvec : (PA, BF) = PA • (1, 0) + BF • (0, 1) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, hL1, hL2, smul_eq_mul, smul_eq_mul]
    have hP : PA * (1 / PA ^ α) = PA ^ (1 - α) := by
      rw [Real.rpow_sub hPA, Real.rpow_one]; ring
    have hB : BF * (1 / BF ^ α) = BF ^ (1 - α) := by
      rw [Real.rpow_sub hBF, Real.rpow_one]; ring
    rw [hP, hB]
  have heq_pows : (PA + BF) ^ (1 - α) = PA ^ (1 - α) + BF ^ (1 - α) := by
    rw [← hL_sum]; exact hdiag2.unique hdiag
  have h1α_pos : 0 < 1 - α := sub_pos.mpr h1
  have h1α_lt : 1 - α < 1 := by linarith
  have hS : 0 < PA + BF := add_pos hPA hBF
  have hr1 : (PA / (PA + BF)) < (PA / (PA + BF)) ^ (1 - α) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (div_pos hPA hS) ((div_lt_one hS).mpr (by linarith)) h1α_lt
    rwa [Real.rpow_one] at h
  have hr2 : (BF / (PA + BF)) < (BF / (PA + BF)) ^ (1 - α) := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (div_pos hBF hS) ((div_lt_one hS).mpr (by linarith)) h1α_lt
    rwa [Real.rpow_one] at h
  rw [Real.div_rpow hPA.le hS.le] at hr1
  rw [Real.div_rpow hBF.le hS.le] at hr2
  have hsum : 1 < (PA ^ (1 - α) + BF ^ (1 - α)) / (PA + BF) ^ (1 - α) := by
    calc 1 = PA / (PA + BF) + BF / (PA + BF) := by field_simp [hS.ne']
      _ < PA ^ (1 - α) / (PA + BF) ^ (1 - α) + BF ^ (1 - α) / (PA + BF) ^ (1 - α) :=
          add_lt_add hr1 hr2
      _ = (PA ^ (1 - α) + BF ^ (1 - α)) / (PA + BF) ^ (1 - α) := by ring
  rw [← heq_pows, div_self (Real.rpow_pos_of_pos hS _).ne'] at hsum
  linarith

/-- Appendix B (`app:twoway`): for `α ∈ (0, 1)`, `Z_{α,2D}` is NOT differentiable anywhere
on the cancellation locus `I_twoway = 0`. -/
theorem Z_twoway_not_differentiableAt_cancellation {W_pos PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hPA : 0 < PA) (hBF : 0 < BF)
    (hI : I_twoway W_pos PA W_pitch BF α = 0) :
    ¬ DifferentiableAt ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (W_pos, W_pitch) := by
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hg_pos : 0 < gamma α := by linarith
  by_cases hW₁ : W_pos = 0
  · subst hW₁
    have hW₂ : W_pitch = 0 := by
      unfold I_twoway signedPow at hI
      rw [Real.sign_zero, zero_mul, zero_div, zero_add] at hI
      by_contra hne
      have hBFpow : BF ^ (gamma α - 1) ≠ 0 := (Real.rpow_pos_of_pos hBF _).ne'
      have hs : Real.sign W_pitch ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [Real.sign_of_neg hneg]; norm_num
        · rw [Real.sign_of_pos hpos]; norm_num
      have hnonzero : Real.sign W_pitch * |W_pitch| ^ gamma α / BF ^ (gamma α - 1) ≠ 0 :=
        div_ne_zero (mul_ne_zero hs (Real.rpow_pos_of_pos (abs_pos.mpr hne) _).ne') hBFpow
      exact hnonzero hI
    subst hW₂
    exact Z_twoway_not_differentiableAt_origin h0 h1 hPA hBF
  · intro hdiff
    let f : ℝ → ℝ := fun t => Z_twoway (W_pos + t) PA W_pitch BF α
    let I : ℝ → ℝ := fun t => I_twoway (W_pos + t) PA W_pitch BF α
    have hf_diff : DifferentiableAt ℝ f 0 := by
      have hp : DifferentiableAt ℝ (fun t : ℝ => (W_pos + t, W_pitch)) 0 :=
        ((differentiableAt_const W_pos).add differentiableAt_id).prodMk (differentiableAt_const W_pitch)
      have hdiff' : DifferentiableAt ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α)
          ((fun t : ℝ => (W_pos + t, W_pitch)) 0) := by
        simpa using hdiff
      exact hdiff'.comp 0 hp
    have hf_tend := hf_diff.hasDerivAt.tendsto_slope
    have hf_gt : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
      hf_tend.mono_left (nhdsWithin_mono 0 fun _ ht => (lt_of_lt_of_le ht le_rfl).ne')
    let c : ℝ := gamma α * |W_pos| ^ (gamma α - 1) / PA ^ (gamma α - 1)
    have hc_pos : 0 < c := by
      dsimp [c]
      exact div_pos (mul_pos hg_pos (Real.rpow_pos_of_pos (abs_pos.mpr hW₁) _))
        (Real.rpow_pos_of_pos hPA _)
    have hI_deriv : HasDerivAt I c 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => W_pos + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) W_pos).add (hasDerivAt_id (0 : ℝ))
      have hd2 : HasDerivAt (fun w => I_twoway w PA W_pitch BF α) c (W_pos + 0) := by
        rw [add_zero]; unfold I_twoway; exact ((signedPow_hasDerivAt hg1 W_pos).div_const _).add_const _
      simpa [I] using hd2.comp 0 hd1
    have hI_slope : Tendsto (fun t : ℝ => I t / t) (𝓝[>] 0) (𝓝 c) := by
      have h0_eq : I 0 = 0 := by dsimp [I]; rw [add_zero]; exact hI
      have hts := hI_deriv.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun _ ht => (lt_of_lt_of_le ht le_rfl).ne')
      refine hts.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [zero_add, h0_eq, sub_zero, smul_eq_mul, div_eq_inv_mul]
    have hev_I_half : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / 2 < I t / t :=
      hI_slope.eventually (Ioi_mem_nhds (by linarith))
    have hslope_atTop : Tendsto (slope f 0) (𝓝[>] 0) atTop := by
      have ht_atTop : Tendsto (fun t : ℝ => (c / 2) ^ (1 - α) * t ^ (-α)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr h0)).const_mul_atTop (by positivity)
      refine tendsto_atTop_mono' (𝓝[>] 0) ?_ ht_atTop
      filter_upwards [self_mem_nhdsWithin, hev_I_half] with t (ht : 0 < t) hIt
      have hI_pos : 0 < I t := by
        have hmul := mul_lt_mul_of_pos_right hIt ht
        rw [div_mul_cancel₀ _ ht.ne'] at hmul
        have hpos : 0 < (c / 2) * t := mul_pos (half_pos hc_pos) ht
        linarith
      have hf0 : f 0 = 0 := by
        dsimp [f]; unfold Z_twoway; rw [add_zero, hI, signedPow_zero_left (one_div_pos.mpr hg_pos)]
      have hft : f t = (I t) ^ (1 - α) := by
        dsimp [f, I]; unfold Z_twoway
        rw [signedPow_nonneg hI_pos.le (one_div_pos.mpr hg_pos), one_div_gamma]
      have hsl : slope f 0 t = (I t / t) ^ (1 - α) * t ^ (-α) := by
        rw [slope, sub_zero, vsub_eq_sub, hf0, sub_zero, smul_eq_mul, hft]
        have hI_split : I t = (I t / t) * t := (div_mul_cancel₀ _ ht.ne').symm
        conv_lhs => rw [hI_split, Real.mul_rpow (by linarith) ht.le]
        calc t⁻¹ * ((I t / t) ^ (1 - α) * t ^ (1 - α))
            = (I t / t) ^ (1 - α) * (t ^ (-1 : ℝ) * t ^ (1 - α)) := by
              rw [← Real.rpow_neg_one t]; ring
          _ = (I t / t) ^ (1 - α) * t ^ (-α) := by
              rw [← Real.rpow_add ht, show (-1 : ℝ) + (1 - α) = -α by ring]
      rw [hsl]
      have hpow_le : (c / 2) ^ (1 - α) ≤ (I t / t) ^ (1 - α) :=
        Real.rpow_le_rpow (by linarith) hIt.le (sub_pos.mpr h1).le
      exact mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos ht _).le
    exact not_tendsto_nhds_of_tendsto_atTop hslope_atTop (deriv f 0) hf_gt

theorem Z_twoway_half_opposite_sign {W₁ N₁ W₂ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h1 : 0 ≤ W₁) (h2 : W₂ < 0) :
    let Z₁ := Z_alpha W₁ N₁ (1 / 2)
    let Z₂ := Z_alpha W₂ N₂ (1 / 2)
    Z_twoway W₁ N₁ W₂ N₂ (1 / 2) =
      Real.sign (Z₁ ^ 2 - Z₂ ^ 2) * Real.sqrt |Z₁ ^ 2 - Z₂ ^ 2| := by
  intro Z₁ Z₂
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hI : I_twoway W₁ N₁ W₂ N₂ (1 / 2) = Z₁ ^ 2 - Z₂ ^ 2 := by
    unfold I_twoway
    rw [twoway_I_alt_form hN₁ (by norm_num), twoway_I_alt_form hN₂ (by norm_num), hg]
    have hZ1_nn : 0 ≤ Z₁ := by dsimp [Z₁, Z_alpha]; positivity
    have hZ2_neg : Z₂ < 0 := by
      dsimp [Z₂, Z_alpha]
      exact div_neg_of_neg_of_pos h2 (Real.rpow_pos_of_pos hN₂ _)
    rw [signedPow_nonneg hZ1_nn (by norm_num), signedPow_neg hZ2_neg, Real.rpow_two, Real.rpow_two]
    ring
  unfold Z_twoway signedPow
  rw [hg, hI, ← Real.sqrt_eq_rpow]

/-- Sec. 3.5 & Appendix B (`app:twoway`): unconditional signed-Euclidean form of `Z_{1/2, 2D}`
on `ℝ²`, `sgn(I_{1/2}) √|I_{1/2}|` with `I_{1/2} = |Z₁| Z₁ + |Z₂| Z₂`. -/
theorem Z_twoway_half_signed_euclidean {W₁ N₁ W₂ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    let Z₁ := Z_alpha W₁ N₁ (1 / 2)
    let Z₂ := Z_alpha W₂ N₂ (1 / 2)
    let I := |Z₁| * Z₁ + |Z₂| * Z₂
    Z_twoway W₁ N₁ W₂ N₂ (1 / 2) = Real.sign I * Real.sqrt |I| := by
  intro Z₁ Z₂ I
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hsp2 : ∀ x : ℝ, signedPow x 2 = |x| * x := by
    intro x
    unfold signedPow
    rw [Real.rpow_two]
    calc Real.sign x * |x| ^ 2
        = (Real.sign x * |x|) * |x| := by ring
      _ = x * |x| := by rw [real_sign_mul_abs]
      _ = |x| * x := mul_comm x |x|
  have hI : I_twoway W₁ N₁ W₂ N₂ (1 / 2) = I := by
    unfold I_twoway
    rw [twoway_I_alt_form hN₁ (by norm_num), twoway_I_alt_form hN₂ (by norm_num), hg]
    rw [hsp2 Z₁, hsp2 Z₂]
  unfold Z_twoway signedPow
  rw [hg, hI, ← Real.sqrt_eq_rpow]

theorem Z_twoway_half_both_neg {W₁ N₁ W₂ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h1 : W₁ ≤ 0) (h2 : W₂ ≤ 0) :
    Z_twoway W₁ N₁ W₂ N₂ (1 / 2) =
      -Real.sqrt (Z_alpha W₁ N₁ (1 / 2) ^ 2 + Z_alpha W₂ N₂ (1 / 2) ^ 2) := by
  rw [Z_twoway_half_signed_euclidean hN₁ hN₂]
  set Z₁ := Z_alpha W₁ N₁ (1 / 2)
  set Z₂ := Z_alpha W₂ N₂ (1 / 2)
  have hZ1 : Z₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 (Real.rpow_pos_of_pos hN₁ _).le
  have hZ2 : Z₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h2 (Real.rpow_pos_of_pos hN₂ _).le
  have hI : |Z₁| * Z₁ + |Z₂| * Z₂ = -(Z₁ ^ 2 + Z₂ ^ 2) := by
    rw [abs_of_nonpos hZ1, abs_of_nonpos hZ2]; ring
  rw [hI, abs_neg, abs_of_nonneg (by positivity)]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg Z₁) (sq_nonneg Z₂)) with h0 | hpos
  · rw [← h0]; simp [Real.sign_zero]
  · rw [Real.sign_of_neg (neg_lt_zero.mpr hpos)]; ring

/-- Appendix B: under opposite signs, `Z_twoway` and `Z_pool` cannot be ordered in general. -/
theorem twoway_zpool_opposite_sign_incomparable :
    (∃ W₁ N₁ W₂ N₂ : ℝ, 0 < W₁ ∧ 0 < N₁ ∧ W₂ < 0 ∧ 0 < N₂ ∧
      Z_twoway W₁ N₁ W₂ N₂ (1 / 2) > Z_pool W₁ N₁ W₂ N₂ (1 / 2)) ∧
    (∃ W₁ N₁ W₂ N₂ : ℝ, 0 < W₁ ∧ 0 < N₁ ∧ W₂ < 0 ∧ 0 < N₂ ∧
      Z_twoway W₁ N₁ W₂ N₂ (1 / 2) < Z_pool W₁ N₁ W₂ N₂ (1 / 2)) := by
  constructor
  · refine ⟨10, 100, -2, 10000, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
    have hI : I_twoway 10 100 (-2) 10000 (1 / 2) = 1 - 1 / 2500 := by
      unfold I_twoway
      rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
      rw [signedPow_nonneg (by norm_num) (by norm_num), signedPow_neg (by norm_num)]
      norm_num
    have hZ1 : Z_twoway 10 100 (-2) 10000 (1 / 2) = Real.sqrt (1 - 1 / 2500) := by
      unfold Z_twoway
      rw [hI, hg, signedPow_nonneg (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
    have hP : Z_pool 10 100 (-2) 10000 (1 / 2) = 8 / Real.sqrt 10100 := by
      unfold Z_pool; rw [← Real.sqrt_eq_rpow]; norm_num
    rw [gt_iff_lt, hZ1, hP]
    have h1 : (8 / Real.sqrt 10100) ^ 2 < 1 - 1 / 2500 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq (by positivity)] at hlt
  · refine ⟨10, 100, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
    have hI : I_twoway 10 100 (-1) 1 (1 / 2) = 0 := by
      unfold I_twoway
      rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
      rw [signedPow_nonneg (by norm_num) (by norm_num), signedPow_neg (by norm_num)]
      norm_num
    have hZ : Z_twoway 10 100 (-1) 1 (1 / 2) = 0 := by
      unfold Z_twoway
      rw [hI, hg, signedPow_zero_left (by norm_num)]
    have hP : 0 < Z_pool 10 100 (-1) 1 (1 / 2) := by
      unfold Z_pool
      exact div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    linarith

/-! ## Section 12: Section 3.3 OLS σ² Estimation & Remark 5 Ordered-Pair Identity -/

theorem ols_constant_rate_rss_eq_lagrange {ι : Type*} (s : Finset ι)
    (W N : ι → ℝ) (hN : ∀ j ∈ s, 0 < N j) (hS : ∑ j ∈ s, N j ≠ 0) :
    let r_hat := (∑ j ∈ s, W j) / (∑ j ∈ s, N j)
    ∑ j ∈ s, (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j)) ^ 2 =
      (∑ j ∈ s, W j ^ 2 / N j) - (∑ j ∈ s, W j) ^ 2 / (∑ j ∈ s, N j) := by
  intro r_hat
  have hterm : ∀ j ∈ s,
      (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j)) ^ 2 =
        W j ^ 2 / N j - 2 * r_hat * W j + r_hat ^ 2 * N j := by
    intro j hj
    have hNj := hN j hj
    have hsne : Real.sqrt (N j) ≠ 0 := (Real.sqrt_pos.mpr hNj).ne'
    have hsq : Real.sqrt (N j) ^ 2 = N j := Real.sq_sqrt hNj.le
    calc (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j)) ^ 2
        = W j ^ 2 / Real.sqrt (N j) ^ 2 - 2 * r_hat * W j * (Real.sqrt (N j) / Real.sqrt (N j)) +
            r_hat ^ 2 * Real.sqrt (N j) ^ 2 := by ring
      _ = W j ^ 2 / N j - 2 * r_hat * W j + r_hat ^ 2 * N j := by
            rw [hsq, div_self hsne, mul_one]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp [r_hat]
  field_simp [hS]
  ring

theorem ols_constant_rate_minimizer {ι : Type*} (s : Finset ι)
    (W N : ι → ℝ) (hN : ∀ j ∈ s, 0 < N j) (hS : ∑ j ∈ s, N j ≠ 0) (r : ℝ) :
    let r_hat := (∑ j ∈ s, W j) / (∑ j ∈ s, N j)
    ∑ j ∈ s, (W j / Real.sqrt (N j) - r * Real.sqrt (N j)) ^ 2 =
      ∑ j ∈ s, (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j)) ^ 2 +
        (r - r_hat) ^ 2 * (∑ j ∈ s, N j) := by
  intro r_hat
  have hterm : ∀ j ∈ s,
      (W j / Real.sqrt (N j) - r * Real.sqrt (N j)) ^ 2 =
        (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j)) ^ 2 +
          2 * (r_hat - r) * (W j - r_hat * N j) +
          (r - r_hat) ^ 2 * N j := by
    intro j hj
    have hNj := hN j hj
    have hsne : Real.sqrt (N j) ≠ 0 := (Real.sqrt_pos.mpr hNj).ne'
    have hsq : Real.sqrt (N j) ^ 2 = N j := Real.sq_sqrt hNj.le
    calc (W j / Real.sqrt (N j) - r * Real.sqrt (N j)) ^ 2
        = (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j) + (r_hat - r) * Real.sqrt (N j)) ^ 2 := by
            ring
      _ = (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j)) ^ 2 +
            2 * (r_hat - r) * (W j * (Real.sqrt (N j) / Real.sqrt (N j)) - r_hat * Real.sqrt (N j) ^ 2) +
            (r - r_hat) ^ 2 * Real.sqrt (N j) ^ 2 := by ring
      _ = (W j / Real.sqrt (N j) - r_hat * Real.sqrt (N j)) ^ 2 +
            2 * (r_hat - r) * (W j - r_hat * N j) +
            (r - r_hat) ^ 2 * N j := by rw [div_self hsne, mul_one, hsq]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : ∑ j ∈ s, (W j - r_hat * N j) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [r_hat]
    field_simp [hS]
    ring
  rw [hcross, mul_zero, add_zero]

/-- Exact ordered-pair form of Remark 5 (`rem:partition`, Eq. 14). -/
theorem rem_partition_ordered_pairs {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (W N : ι → ℝ) (hN : ∀ j ∈ s, 0 < N j) (hS : 0 < ∑ j ∈ s, N j) :
    (∑ j ∈ s, W j ^ 2 / N j) - (∑ j ∈ s, W j) ^ 2 / (∑ j ∈ s, N j) =
      (1 / ∑ j ∈ s, N j) *
        ∑ j ∈ s, ∑ k ∈ s with j < k, N j * N k * (W j / N j - W k / N k) ^ 2 := by
  let f : ι → ι → ℝ := fun j k => N j * N k * (W j / N j - W k / N k) ^ 2
  have hsymm : ∀ j k, f j k = f k j := by
    intro j k; dsimp [f]; ring
  have hdiag : ∀ j, f j j = 0 := by
    intro j; dsimp [f]; ring
  have hsplit : ∑ j ∈ s, ∑ k ∈ s, f j k = 2 * ∑ j ∈ s, ∑ k ∈ s with j < k, f j k := by
    have hrow : ∀ j ∈ s,
        ∑ k ∈ s, f j k = (∑ k ∈ s with j < k, f j k) + (∑ k ∈ s with k < j, f j k) := by
      intro j hj
      have hpart1 : ∑ k ∈ s, f j k =
          (∑ k ∈ s with j < k, f j k) + (∑ k ∈ s with ¬ (j < k), f j k) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      have hpart2 : ∑ k ∈ s with ¬ (j < k), f j k =
          (∑ k ∈ s with ¬ (j < k) ∧ k = j, f j k) +
          (∑ k ∈ s with ¬ (j < k) ∧ k ≠ j, f j k) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun k => ¬ (j < k)) (fun k => k = j)]
        simp [Finset.filter_filter]
      have hdiag_sum : ∑ k ∈ s with ¬ (j < k) ∧ k = j, f j k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_filter] at hk
        rw [hk.2.2, hdiag]
      have hlt_eq : (s.filter fun k => ¬ (j < k) ∧ k ≠ j) = s.filter fun k => k < j := by
        ext k; simp only [Finset.mem_filter, not_lt]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, lt_of_le_of_ne h2 h3⟩,
               fun ⟨h1, h2⟩ => ⟨h1, h2.le, h2.ne⟩⟩
      rw [hpart1, hpart2, hdiag_sum, zero_add, hlt_eq]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
    have hswap :
        (∑ j ∈ s, ∑ k ∈ s with k < j, f j k) =
          ∑ k ∈ s, ∑ j ∈ s with k < j, f k j := by
      simp only [Finset.sum_filter]
      calc ∑ j ∈ s, ∑ k ∈ s, (if k < j then f j k else 0)
          = ∑ k ∈ s, ∑ j ∈ s, (if k < j then f j k else 0) := Finset.sum_comm
        _ = ∑ k ∈ s, ∑ j ∈ s, (if k < j then f k j else 0) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp [hsymm]
    rw [hswap]
    ring
  have hlag := (rem_partition_general_lagrange s W N hN hS).1
  change (∑ j ∈ s, W j ^ 2 / N j) - (∑ j ∈ s, W j) ^ 2 / (∑ j ∈ s, N j) =
    (1 / (2 * ∑ j ∈ s, N j)) * ∑ j ∈ s, ∑ k ∈ s, f j k at hlag
  rw [hlag, hsplit]
  dsimp only [f]
  field_simp [hS.ne']

section OLS_Variance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem ols_season_homoscedastic {m : ℕ} (W : Fin m → Ω → ℝ) (N : Fin m → ℝ) {σ : ℝ}
    (hN : ∀ j, 0 < N j) (hvar : ∀ j, variance (W j) μ = N j * σ ^ 2) (j : Fin m) :
    variance (fun ω => W j ω / Real.sqrt (N j)) μ = σ ^ 2 := by
  have heq : (fun ω => W j ω / Real.sqrt (N j)) = fun ω => (Real.sqrt (N j))⁻¹ * W j ω := by
    ext ω; rw [div_eq_inv_mul]
  rw [heq, variance_const_mul, hvar j]
  have hspos : 0 < Real.sqrt (N j) := Real.sqrt_pos.mpr (hN j)
  have hsq : Real.sqrt (N j) ^ 2 = N j := Real.sq_sqrt (hN j).le
  rw [inv_pow, hsq]
  field_simp [(hN j).ne']

theorem ols_rss_unbiased {m : ℕ} (hm : 0 < m) (W : Fin m → Ω → ℝ) (N : Fin m → ℝ) {r σ : ℝ}
    (hN : ∀ j, 0 < N j)
    (hL2 : ∀ j, MemLp (W j) 2 μ)
    (hmean : ∀ j, ∫ ω, W j ω ∂μ = r * N j)
    (hvar : ∀ j, variance (W j) μ = N j * σ ^ 2)
    (huncorr : ∀ j k, j ≠ k → cov[W j, W k; μ] = 0) :
    ∫ ω, (∑ j : Fin m, (W j ω / Real.sqrt (N j) -
        ((∑ i : Fin m, W i ω) / (∑ i : Fin m, N i)) * Real.sqrt (N j)) ^ 2) ∂μ =
      ((m : ℝ) - 1) * σ ^ 2 := by
  let N_tot : ℝ := ∑ i : Fin m, N i
  have hN_tot_pos : 0 < N_tot := Finset.sum_pos (fun j _ => hN j)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hpt : ∀ ω : Ω,
      ∑ j : Fin m, (W j ω / Real.sqrt (N j) -
        ((∑ i : Fin m, W i ω) / N_tot) * Real.sqrt (N j)) ^ 2 =
      (∑ j : Fin m, W j ω ^ 2 / N j) - (∑ i : Fin m, W i ω) ^ 2 / N_tot := by
    intro ω
    exact ols_constant_rate_rss_eq_lagrange Finset.univ (fun j => W j ω) N
      (fun j _ => hN j) hN_tot_pos.ne'
  change ∫ ω, (∑ j : Fin m, (W j ω / Real.sqrt (N j) -
      ((∑ i : Fin m, W i ω) / N_tot) * Real.sqrt (N j)) ^ 2) ∂μ = ((m : ℝ) - 1) * σ ^ 2
  simp_rw [hpt]
  have hint_sq : ∀ j, Integrable (fun ω => W j ω ^ 2) μ := fun j => by
    have hmul := (hL2 j).integrable_mul (hL2 j)
    simpa [pow_two] using hmul
  have hint_term : ∀ j, Integrable (fun ω => W j ω ^ 2 / N j) μ :=
    fun j => (hint_sq j).div_const (N j)
  have hW_sum_L2 : MemLp (fun ω => ∑ i : Fin m, W i ω) 2 μ :=
    memLp_finset_sum Finset.univ (fun i _ => hL2 i)
  have hint_sum_sq : Integrable (fun ω => (∑ i : Fin m, W i ω) ^ 2 / N_tot) μ := by
    have hmul := hW_sum_L2.integrable_mul hW_sum_L2
    have hsq : Integrable (fun ω => (∑ i : Fin m, W i ω) ^ 2) μ := by
      simpa [pow_two] using hmul
    exact hsq.div_const N_tot
  rw [integral_sub (integrable_finset_sum _ fun j _ => hint_term j) hint_sum_sq,
      integral_finset_sum _ fun j _ => hint_term j]
  have hE_term : ∀ j : Fin m, ∫ ω, W j ω ^ 2 / N j ∂μ = σ ^ 2 + r ^ 2 * N j := by
    intro j
    rw [integral_div, show ∫ ω, W j ω ^ 2 ∂μ = μ[W j ^ 2] from rfl]
    have hv := variance_eq_sub (hL2 j)
    have hsq : μ[W j ^ 2] = N j * σ ^ 2 + (r * N j) ^ 2 := by
      rw [hvar j, show μ[W j] = r * N j from hmean j] at hv
      linarith
    rw [hsq]
    field_simp [(hN j).ne']
  have hE_sum : ∫ ω, (∑ i : Fin m, W i ω) ∂μ = r * N_tot := by
    rw [integral_finset_sum _ fun i _ => (hL2 i).integrable one_le_two]
    simp_rw [hmean, ← Finset.mul_sum]
    rfl
  have hV_sum : variance (fun ω => ∑ i : Fin m, W i ω) μ = N_tot * σ ^ 2 := by
    rw [variance_fun_sum hL2]
    have hinner : ∀ i : Fin m, ∑ k : Fin m, cov[W i, W k; μ] = N i * σ ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hL2 i).aemeasurable, hvar i]
      · intro k _ hki; exact huncorr i k hki.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, ← Finset.sum_mul]
    rfl
  have hE_tot_term :
      ∫ ω, (∑ i : Fin m, W i ω) ^ 2 / N_tot ∂μ = σ ^ 2 + r ^ 2 * N_tot := by
    rw [integral_div]
    have hv := variance_eq_sub hW_sum_L2
    change variance (fun ω => ∑ i : Fin m, W i ω) μ =
        (∫ ω, (∑ i : Fin m, W i ω) ^ 2 ∂μ) - (∫ ω, (∑ i : Fin m, W i ω) ∂μ) ^ 2 at hv
    have hsq : ∫ ω, (∑ i : Fin m, W i ω) ^ 2 ∂μ = N_tot * σ ^ 2 + (r * N_tot) ^ 2 := by
      rw [hV_sum, hE_sum] at hv
      linarith
    rw [hsq]
    field_simp [hN_tot_pos.ne']
  simp_rw [hE_term, hE_tot_term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
           Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change (m : ℝ) * σ ^ 2 + r ^ 2 * N_tot - (σ ^ 2 + r ^ 2 * N_tot) = ((m : ℝ) - 1) * σ ^ 2
  ring

end OLS_Variance

/-! ## Section 13: Appendix H Variance, Delta-Method, and Rounding Scaling -/

section AppendixH_Uncertainty

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem zpool_var_eq_sigma_sq (W₁ W₂ : Ω → ℝ) {PA BF σ : ℝ}
    (h1 : MemLp W₁ 2 μ) (h2 : MemLp W₂ 2 μ)
    (huncorr : cov[W₁, W₂; μ] = 0)
    (hv1 : variance W₁ μ = PA * σ ^ 2) (hv2 : variance W₂ μ = BF * σ ^ 2)
    (hsum : 0 < PA + BF) :
    variance (fun ω => Z_pool (W₁ ω) PA (W₂ ω) BF (1 / 2)) μ = σ ^ 2 := by
  have heq : (fun ω => Z_pool (W₁ ω) PA (W₂ ω) BF (1 / 2)) =
      fun ω => (Real.sqrt (PA + BF))⁻¹ * (W₁ ω + W₂ ω) := by
    ext ω; unfold Z_pool; rw [← Real.sqrt_eq_rpow, div_eq_inv_mul]
  rw [heq, variance_const_mul, variance_fun_add h1 h2, huncorr, hv1, hv2]
  have hsq : Real.sqrt (PA + BF) ^ 2 = PA + BF := Real.sq_sqrt hsum.le
  rw [inv_pow, hsq]
  field_simp [hsum.ne']
  ring

theorem unweighted_sum_var_eq_two_sigma_sq (W₁ W₂ : Ω → ℝ) {PA BF σ : ℝ}
    (h1 : MemLp W₁ 2 μ) (h2 : MemLp W₂ 2 μ)
    (huncorr : cov[W₁, W₂; μ] = 0)
    (hv1 : variance W₁ μ = PA * σ ^ 2) (hv2 : variance W₂ μ = BF * σ ^ 2)
    (hPA : 0 < PA) (hBF : 0 < BF) :
    variance (fun ω => Z_alpha (W₁ ω) PA (1 / 2) + Z_alpha (W₂ ω) BF (1 / 2)) μ = 2 * σ ^ 2 := by
  let X₁ : Ω → ℝ := fun ω => (Real.sqrt PA)⁻¹ * W₁ ω
  let X₂ : Ω → ℝ := fun ω => (Real.sqrt BF)⁻¹ * W₂ ω
  have hX1 : MemLp X₁ 2 μ := h1.const_mul _
  have hX2 : MemLp X₂ 2 μ := h2.const_mul _
  have heq : (fun ω => Z_alpha (W₁ ω) PA (1 / 2) + Z_alpha (W₂ ω) BF (1 / 2)) =
      fun ω => X₁ ω + X₂ ω := by
    ext ω; unfold Z_alpha
    dsimp only [X₁, X₂]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_inv_mul, div_eq_inv_mul]
  rw [heq, variance_fun_add hX1 hX2]
  have hcov : cov[X₁, X₂; μ] = 0 := by
    dsimp [X₁, X₂]
    rw [covariance_const_mul_left, covariance_const_mul_right, huncorr, mul_zero, mul_zero]
  have hvX1 : variance X₁ μ = σ ^ 2 := by
    dsimp [X₁]; rw [variance_const_mul, hv1, inv_pow, Real.sq_sqrt hPA.le]
    field_simp [hPA.ne']
  have hvX2 : variance X₂ μ = σ ^ 2 := by
    dsimp [X₂]; rw [variance_const_mul, hv2, inv_pow, Real.sq_sqrt hBF.le]
    field_simp [hBF.ne']
  rw [hcov, hvX1, hvX2]
  ring

theorem diff_two_players_sd (Z₁ Z₂ : Ω → ℝ) {σ : ℝ}
    (h1 : MemLp Z₁ 2 μ) (h2 : MemLp Z₂ 2 μ)
    (huncorr : cov[Z₁, Z₂; μ] = 0)
    (hv1 : variance Z₁ μ = σ ^ 2) (hv2 : variance Z₂ μ = σ ^ 2)
    (hσ : 0 ≤ σ) :
    variance (fun ω => Z₁ ω - Z₂ ω) μ = 2 * σ ^ 2 ∧
      Real.sqrt (variance (fun ω => Z₁ ω - Z₂ ω) μ) = Real.sqrt 2 * σ := by
  have hvar : variance (fun ω => Z₁ ω - Z₂ ω) μ = 2 * σ ^ 2 := by
    rw [variance_fun_sub h1 h2, huncorr, hv1, hv2]
    ring
  refine ⟨hvar, ?_⟩
  rw [hvar, Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ]

/-- Appendix H (`app:uncert`): Baseball-Reference's leverage multiplier `(1 + L)/2`
applied to `WAA` with deterministic replacement runs `R_rep` scales variance by `((1 + L)/2)²`. -/
theorem app_h_leverage_variance_scaling (X : Ω → ℝ) (L R_rep : ℝ) (hX : MemLp X 2 μ) :
    variance (fun ω => ((1 + L) / 2) * X ω + R_rep) μ = ((1 + L) / 2) ^ 2 * variance X μ := by
  rw [variance_add_const (hX.aestronglyMeasurable.const_mul _) R_rep, variance_const_mul]

/-- Appendix H (`app:uncert`): ratio of standard deviations between two leverage groups
`L₁, L₂ > -1` equals `(1 + L₁)/(1 + L₂)`. -/
theorem app_h_leverage_sd_ratio (X : Ω → ℝ) {L₁ L₂ R₁ R₂ : ℝ}
    (hX : MemLp X 2 μ) (hV : 0 < variance X μ) (hL₁ : -1 < L₁) (hL₂ : -1 < L₂) :
    Real.sqrt (variance (fun ω => ((1 + L₁) / 2) * X ω + R₁) μ) /
      Real.sqrt (variance (fun ω => ((1 + L₂) / 2) * X ω + R₂) μ) =
    (1 + L₁) / (1 + L₂) := by
  rw [app_h_leverage_variance_scaling X L₁ R₁ hX, app_h_leverage_variance_scaling X L₂ R₂ hX]
  have h1 : 0 < (1 + L₁) / 2 := by linarith
  have h2 : 0 < (1 + L₂) / 2 := by linarith
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq h1.le, Real.sqrt_sq h2.le]
  have hsd : Real.sqrt (variance X μ) ≠ 0 := (Real.sqrt_pos.mpr hV).ne'
  field_simp [hsd]

end AppendixH_Uncertainty

/-- Appendix H: first-order gradient and unit-norm gradient squared of the Euclidean
quadrature `√(z₁² + z₂²)` away from `(0, 0)` (delta-method variance `‖∇‖² σ² = σ²`). -/
theorem delta_method_quadrature_grad_norm_sq {z₁ z₂ : ℝ} (hne : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    0 < z₁ ^ 2 + z₂ ^ 2 ∧
    HasFDerivAt (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      ((z₁ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (z₂ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (z₁, z₂) ∧
    (z₁ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2)) ^ 2 + (z₂ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2)) ^ 2 = 1 := by
  have hss_pos : 0 < z₁ ^ 2 + z₂ ^ 2 := by
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  have hf : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
      ((2 * z₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * z₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z₁, z₂) := by
    have hf1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z₁, z₂))).pow 2)
    have hf2 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z₁, z₂))).pow 2)
    convert hf1.add hf2 using 1
    simp [Nat.cast_ofNat, mul_comm]
  have hsqrt := hf.sqrt hss_pos.ne'
  have hsne : Real.sqrt (z₁ ^ 2 + z₂ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hss_pos).ne'
  refine ⟨hss_pos, ?_, ?_⟩
  · convert hsqrt using 1
    ext <;> simp <;> field_simp [hsne]
  · have hsq : Real.sqrt (z₁ ^ 2 + z₂ ^ 2) ^ 2 = z₁ ^ 2 + z₂ ^ 2 := Real.sq_sqrt hss_pos.le
    rw [div_pow, div_pow, hsq]
    field_simp [hss_pos.ne']

/-- Appendix H (`app:uncert`): for both coordinates negative (away from `(0, 0)`),
`-√(z₁² + z₂²)` also has unit-norm gradient (`‖∇‖² = 1`). -/
theorem delta_method_quadrature_both_neg_grad_norm_sq {z₁ z₂ : ℝ} (hne : z₁ ≠ 0 ∨ z₂ ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => -Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
      ((-(z₁ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-(z₂ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (z₁, z₂) ∧
    (-(z₁ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2))) ^ 2 +
      (-(z₂ / Real.sqrt (z₁ ^ 2 + z₂ ^ 2))) ^ 2 = 1 := by
  obtain ⟨_, hfd, hnorm⟩ := delta_method_quadrature_grad_norm_sq hne
  refine ⟨?_, ?_⟩
  · convert hfd.neg using 1
    ext <;> simp
  · simpa [neg_sq] using hnorm

/-- Appendix H (`app:uncert`): for opposite-sign coordinates away from the cancellation
locus `z₁² = z₂²` (with both `z₁, z₂ ≠ 0`), the delta-method variance multiplier `(z₁² + z₂²)/|z₁² - z₂²|`
is strictly greater than `1` (explaining why `Var(Z_{2D}) ≈ σ²` requires same signs or one dominant
coordinate). -/
theorem delta_method_quadrature_opp_sign_grad_norm_gt {z₁ z₂ : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hne : z₁ ^ 2 ≠ z₂ ^ 2) :
    1 < (z₁ / Real.sqrt |z₁ ^ 2 - z₂ ^ 2|) ^ 2 + (-z₂ / Real.sqrt |z₁ ^ 2 - z₂ ^ 2|) ^ 2 := by
  have hdiff_pos : 0 < |z₁ ^ 2 - z₂ ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hsq : Real.sqrt |z₁ ^ 2 - z₂ ^ 2| ^ 2 = |z₁ ^ 2 - z₂ ^ 2| := Real.sq_sqrt hdiff_pos.le
  rw [div_pow, div_pow, hsq, neg_sq, ← add_div, one_lt_div hdiff_pos]
  have hz1_pos : 0 < z₁ ^ 2 := sq_pos_of_ne_zero hz₁
  have hz2_pos : 0 < z₂ ^ 2 := sq_pos_of_ne_zero hz₂
  rcases abs_cases (z₁ ^ 2 - z₂ ^ 2) with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; linarith
  · rw [h1]; linarith

/-- Section 6 & Appendix H: exact rounding shift `Z_α(W + ΔW, N) - Z_α(W, N) = ΔW / N^α` and
magnitude `|ΔZ_α| = |ΔW| / N^α`. -/
theorem app_h_rounding_shift {W ΔW N α : ℝ} (hN : 0 < N) :
    Z_alpha (W + ΔW) N α - Z_alpha W N α = ΔW / N ^ α ∧
    |Z_alpha (W + ΔW) N α - Z_alpha W N α| = |ΔW| / N ^ α := by
  unfold Z_alpha
  have hsub : (W + ΔW) / N ^ α - W / N ^ α = ΔW / N ^ α := by rw [add_div, add_sub_cancel_left]
  refine ⟨hsub, ?_⟩
  rw [hsub, abs_div, abs_of_pos (Real.rpow_pos_of_pos hN α)]

/-- Appendix H: relative rounding perturbation `ΔZ_α / Z_α = ΔW / W` is independent of `α`. -/
theorem rounding_relative_change_alpha_invariant {W ΔW N α : ℝ}
    (hW : W ≠ 0) (hN : 0 < N) :
    (Z_alpha (W + ΔW) N α - Z_alpha W N α) / Z_alpha W N α = ΔW / W := by
  unfold Z_alpha
  have hpow : N ^ α ≠ 0 := (Real.rpow_pos_of_pos hN α).ne'
  field_simp [hW, hpow]
  ring

/-- Appendix H: `Z_{1/5} / Z_{1/2} = N^{0.3}` linking the rounding tolerances. -/
theorem z_ratio_02_05 {W N : ℝ} (hW : W ≠ 0) (hN : 0 < N) :
    Z_alpha W N (1 / 5) / Z_alpha W N (1 / 2) = N ^ ((3 : ℝ) / 10) := by
  unfold Z_alpha
  have h1 : N ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  have h2 : N ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  calc (W / N ^ (1 / 5 : ℝ)) / (W / N ^ (1 / 2 : ℝ))
      = N ^ (1 / 2 : ℝ) / N ^ (1 / 5 : ℝ) := by field_simp [hW, h1, h2]
    _ = N ^ ((1 / 2 : ℝ) - (1 / 5 : ℝ)) := (Real.rpow_sub hN _ _).symm
    _ = N ^ ((3 : ℝ) / 10) := by norm_num

/-! ## Section 14: Additional Corollaries (Sections 3.2, 3.4, 5.5, Appendix C) -/

/-- Two-equation target scaling corollary (Section 5.5 & script 18):
if `log r_f = k₀ + k_r log r + k_N log N` and `log N_f = n₀ + n_r log r + n_N log N`,
then `log (r_f * N_f) = (k₀ + n₀) + (k_r + n_r) log Z_{α*}` with `α* = 1 - (k_N + n_N) / (k_r + n_r)`. -/
theorem prop_target_two_equation {W N r_f N_f k₀ k_r k_N n₀ n_r n_N : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hrf : 0 < r_f) (hNf : 0 < N_f) (hkr : k_r + n_r ≠ 0)
    (hr_eq : Real.log r_f = k₀ + k_r * Real.log (W / N) + k_N * Real.log N)
    (hN_eq : Real.log N_f = n₀ + n_r * Real.log (W / N) + n_N * Real.log N) :
    let α_star := 1 - (k_N + n_N) / (k_r + n_r)
    Real.log (r_f * N_f) = (k₀ + n₀) + (k_r + n_r) * Real.log (Z_alpha W N α_star) := by
  intro α_star
  have hZ_pos : 0 < Z_alpha W N α_star := by unfold Z_alpha; positivity
  have hlogZ : Real.log (Z_alpha W N α_star) = Real.log W - α_star * Real.log N := by
    unfold Z_alpha
    rw [Real.log_div hW.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN]
  rw [Real.log_mul hrf.ne' hNf.ne', hr_eq, hN_eq, hlogZ, Real.log_div hW.ne' hN.ne']
  dsimp [α_star]
  field_simp [hkr]
  ring

/-- Section 3.4: for equal season-form scores `W₁ / S₁^α = W₂ / S₂^α` with season exposures
`E₁, E₂ > 0`, the event-form ratio is `Z_α(W₁, E₁ S₁) / Z_α(W₂, E₂ S₂) = (E₂ / E₁)^α`. -/
theorem prop_gamma_season_vs_event_ratio {W₁ S₁ E₁ W₂ S₂ E₂ α : ℝ}
    (hS₁ : 0 < S₁) (hE₁ : 0 < E₁) (hS₂ : 0 < S₂) (hE₂ : 0 < E₂) (hW₂ : W₂ ≠ 0)
    (hS_eq : W₁ / S₁ ^ α = W₂ / S₂ ^ α) :
    Z_alpha W₁ (E₁ * S₁) α / Z_alpha W₂ (E₂ * S₂) α = (E₂ / E₁) ^ α := by
  unfold Z_alpha
  rw [Real.mul_rpow hE₁.le hS₁.le, Real.mul_rpow hE₂.le hS₂.le, Real.div_rpow hE₂.le hE₁.le]
  have hS1p : S₁ ^ α ≠ 0 := (Real.rpow_pos_of_pos hS₁ α).ne'
  have hS2p : S₂ ^ α ≠ 0 := (Real.rpow_pos_of_pos hS₂ α).ne'
  have hE1p : E₁ ^ α ≠ 0 := (Real.rpow_pos_of_pos hE₁ α).ne'
  have hE2p : E₂ ^ α ≠ 0 := (Real.rpow_pos_of_pos hE₂ α).ne'
  have hW1_eq : W₁ = (W₂ / S₂ ^ α) * S₁ ^ α := (div_eq_iff hS1p).mp hS_eq
  rw [hW1_eq]
  field_simp [hS1p, hS2p, hE1p, hE2p, hW₂]

/-- Appendix C: when `W - r₀ N < 0` and `N > 1`, dividing a negative numerator by `N^α`
reverses monotonicity, making `Z_{α,r₀}` strictly increasing in `α`. -/
theorem prop_null_neg_numerator_strictMono_alpha {W N r₀ α₁ α₂ : ℝ}
    (hneg : W - r₀ * N < 0) (hN : 1 < N) (hα : α₁ < α₂) :
    Z_null W N r₀ α₁ < Z_null W N r₀ α₂ := by
  unfold Z_null
  have hpow : N ^ α₁ < N ^ α₂ := Real.rpow_lt_rpow_of_exponent_lt hN hα
  have hNpos : 0 < N := by linarith
  have hp1 : 0 < N ^ α₁ := Real.rpow_pos_of_pos hNpos α₁
  have hp2 : 0 < N ^ α₂ := Real.rpow_pos_of_pos hNpos α₂
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have hinv : (N ^ α₂)⁻¹ < (N ^ α₁)⁻¹ := inv_strictAnti₀ hp1 hpow
  nlinarith [hneg, hinv]

/-! ## Section 15: Comprehensive Extensions and Strengthenings -/

/-! ### 15.1 Floored Exposure, Exponent Monotonicity, and Empirical Bayes Rate (`eq:family`, Sec. 1 & 3) -/

/-- The floored α-family `Z_α = W / max(N, 1)^α` as defined in Eq. (4) (`eq:family`). -/
def Z_alpha_floored (W N α : ℝ) : ℝ := Z_alpha W (max N 1) α

/-- The floored pooled-exposure score `Z_{α,pool} = (W_pos + W_pitch) / max(PA + BF, 1)^α`
matching Appendix B Eq. (12) at `α = 1/2`. -/
def Z_pool_floored (W_pos PA W_pitch BF α : ℝ) : ℝ :=
  (W_pos + W_pitch) / (max (PA + BF) 1) ^ α

/-- Empirical Bayes shrunken rate `r̂_EB = (W + N₀ r₀) / (N + N₀)` (Sec. 1, Eq. 3). -/
def r_EB (W N N₀ r₀ : ℝ) : ℝ := (W + N₀ * r₀) / (N + N₀)

theorem z_alpha_floored_of_le_one {W N α : ℝ} (hN : N ≤ 1) :
    Z_alpha_floored W N α = W := by
  unfold Z_alpha_floored Z_alpha
  rw [max_eq_right hN, Real.one_rpow, div_one]

theorem z_alpha_floored_of_one_le {W N α : ℝ} (hN : 1 ≤ N) :
    Z_alpha_floored W N α = Z_alpha W N α := by
  unfold Z_alpha_floored
  rw [max_eq_left hN]

/-- Appendix B (`app:twoway`, Eq. 12): `Z_pool_floored` is `Z_alpha_floored` at total value and exposure. -/
theorem Z_pool_floored_eq_z_alpha_floored (W_pos PA W_pitch BF α : ℝ) :
    Z_pool_floored W_pos PA W_pitch BF α = Z_alpha_floored (W_pos + W_pitch) (PA + BF) α := rfl

/-- Appendix B (`app:twoway`, Eq. 12): exact square-root form `(W_pos + W_pitch) / √(max(PA + BF, 1))`. -/
theorem Z_pool_floored_half (W_pos PA W_pitch BF : ℝ) :
    Z_pool_floored W_pos PA W_pitch BF (1 / 2) =
      (W_pos + W_pitch) / Real.sqrt (max (PA + BF) 1) := by
  unfold Z_pool_floored
  rw [Real.sqrt_eq_rpow]

/-- Appendix B (`app:twoway`, Eq. 12): whenever `PA + BF ≥ 1`, `Z_pool_floored` coincides with `Z_pool`. -/
theorem Z_pool_floored_of_one_le {W_pos PA W_pitch BF α : ℝ} (hsum : 1 ≤ PA + BF) :
    Z_pool_floored W_pos PA W_pitch BF α = Z_pool W_pos PA W_pitch BF α := by
  unfold Z_pool_floored Z_pool
  rw [max_eq_left hsum]

/-- Appendix B (`app:twoway`, Eq. 12): whenever `PA + BF ≤ 1` (e.g. zero total exposure),
the floor sets `Z_pool_floored = W_pos + W_pitch`. -/
theorem Z_pool_floored_of_le_one {W_pos PA W_pitch BF α : ℝ} (hsum : PA + BF ≤ 1) :
    Z_pool_floored W_pos PA W_pitch BF α = W_pos + W_pitch := by
  rw [Z_pool_floored_eq_z_alpha_floored, z_alpha_floored_of_le_one hsum]

/-- Appendix B (`app:twoway`, Eq. 12): for integer event counts `PA, BF : ℕ` with `PA + BF > 0`,
`Z_pool_floored` equals `Z_pool`. -/
theorem Z_pool_floored_of_nat_pos (W_pos W_pitch α : ℝ) {PA BF : ℕ} (hpos : 0 < PA + BF) :
    Z_pool_floored W_pos PA W_pitch BF α = Z_pool W_pos PA W_pitch BF α := by
  apply Z_pool_floored_of_one_le
  have h1 : (1 : ℕ) ≤ PA + BF := hpos
  exact_mod_cast h1

/-- Appendix B (`app:twoway`, Eq. 13): Stouffer's weighted combination matches `Z_pool_floored`
whenever `PA ≥ 1` and `BF ≥ 1`. -/
theorem stouffer_eq_zpool_floored {W_pos PA W_pitch BF : ℝ} (hPA : 1 ≤ PA) (hBF : 1 ≤ BF) :
    (Real.sqrt PA * Z_alpha_floored W_pos PA (1 / 2) +
        Real.sqrt BF * Z_alpha_floored W_pitch BF (1 / 2)) /
      Real.sqrt (PA + BF) =
      Z_pool_floored W_pos PA W_pitch BF (1 / 2) := by
  rw [z_alpha_floored_of_one_le hPA, z_alpha_floored_of_one_le hBF,
      Z_pool_floored_of_one_le (by linarith)]
  exact stouffer_eq_zpool (by linarith) (by linarith)

/-- For `W > 0` and `N > 1`, `Z_α` is strictly decreasing in `α`. -/
theorem z_alpha_strictAnti_alpha_of_pos {W N : ℝ} (hW : 0 < W) (hN : 1 < N) :
    StrictAnti (fun α => Z_alpha W N α) := by
  intro α₁ α₂ hα
  unfold Z_alpha
  have hNpos : 0 < N := by linarith
  have hp1 : 0 < N ^ α₁ := Real.rpow_pos_of_pos hNpos α₁
  have hpow : N ^ α₁ < N ^ α₂ := Real.rpow_lt_rpow_of_exponent_lt hN hα
  exact div_lt_div_of_pos_left hW hp1 hpow

/-- For `W < 0` and `N > 1`, `Z_α` is strictly increasing in `α`. -/
theorem z_alpha_strictMono_alpha_of_neg {W N : ℝ} (hW : W < 0) (hN : 1 < N) :
    StrictMono (fun α => Z_alpha W N α) := by
  intro α₁ α₂ hα
  unfold Z_alpha
  dsimp only
  have hNpos : 0 < N := by linarith
  have hp1 : 0 < N ^ α₁ := Real.rpow_pos_of_pos hNpos α₁
  have hp2 : 0 < N ^ α₂ := Real.rpow_pos_of_pos hNpos α₂
  have hpow : N ^ α₁ < N ^ α₂ := Real.rpow_lt_rpow_of_exponent_lt hN hα
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_left (inv_strictAnti₀ hp1 hpow) hW

/-- Eq. (3) (`sec:intro`): `r̂_EB` is a convex combination of raw rate `W/N` and prior `r₀`. -/
theorem r_EB_eq_convex_comb {W N N₀ r₀ : ℝ} (hN : 0 < N) (hN₀ : 0 ≤ N₀) :
    r_EB W N N₀ r₀ = (N / (N + N₀)) * (W / N) + (N₀ / (N + N₀)) * r₀ ∧
      N / (N + N₀) + N₀ / (N + N₀) = 1 := by
  have hsum : N + N₀ ≠ 0 := (by linarith : 0 < N + N₀).ne'
  unfold r_EB
  refine ⟨?_, ?_⟩
  · field_simp [hN.ne', hsum]
  · field_simp [hsum]

/-- Eq. (3) (`sec:intro`): for `N, N₀ > 0`, `r̂_EB` lies strictly between `r₀` and `W/N`
when they differ (`r₀ < W/N`). -/
theorem r_EB_strict_between {W N N₀ r₀ : ℝ} (hN : 0 < N) (hN₀ : 0 < N₀) (hlt : r₀ < W / N) :
    r₀ < r_EB W N N₀ r₀ ∧ r_EB W N N₀ r₀ < W / N := by
  have hsum : 0 < N + N₀ := by linarith
  unfold r_EB
  have h1 : r₀ * (N + N₀) < W + N₀ * r₀ := by
    have := (lt_div_iff₀ hN).mp hlt
    linarith
  have h2 : (W + N₀ * r₀) * N < W * (N + N₀) := by
    have := (lt_div_iff₀ hN).mp hlt
    nlinarith
  refine ⟨(lt_div_iff₀ hsum).mpr h1, ?_⟩
  rw [div_lt_div_iff₀ hsum hN]
  exact h2

/-- Eq. (3) (`sec:intro`): symmetric shrinkage bound when `W/N < r₀`. -/
theorem r_EB_strict_between_rev {W N N₀ r₀ : ℝ} (hN : 0 < N) (hN₀ : 0 < N₀) (hlt : W / N < r₀) :
    W / N < r_EB W N N₀ r₀ ∧ r_EB W N N₀ r₀ < r₀ := by
  have hsum : 0 < N + N₀ := by linarith
  unfold r_EB
  have h1 : W * (N + N₀) < (W + N₀ * r₀) * N := by
    have := (div_lt_iff₀ hN).mp hlt
    nlinarith
  have h2 : W + N₀ * r₀ < r₀ * (N + N₀) := by
    have := (div_lt_iff₀ hN).mp hlt
    linarith
  refine ⟨?_, (div_lt_iff₀ hsum).mpr h2⟩
  rw [div_lt_div_iff₀ hN hsum]
  exact h1

/-- Sec. 1 (`sec:intro`): for full careers (`N → ∞`), `r̂_EB` converges to the raw rate. -/
theorem r_EB_tendsto_rate {W : ℝ → ℝ} {N₀ r₀ r : ℝ} (hN₀ : 0 ≤ N₀)
    (hr : Tendsto (fun N => W N / N) atTop (𝓝 r)) :
    Tendsto (fun N => r_EB (W N) N N₀ r₀) atTop (𝓝 r) := by
  have h_eq : ∀ᶠ N : ℝ in atTop,
      r_EB (W N) N N₀ r₀ = (N / (N + N₀)) * (W N / N) + (N₀ * r₀) / (N + N₀) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have hsum : N + N₀ ≠ 0 := (by linarith : 0 < N + N₀).ne'
    unfold r_EB
    field_simp [hN.ne', hsum]
  have h_w1 : Tendsto (fun N : ℝ => N / (N + N₀)) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun N : ℝ => (1 : ℝ) + N₀ / N) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have h_rec := h_inv.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
    simp only [add_zero, inv_one] at h_rec
    refine h_rec.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have hsum : N + N₀ ≠ 0 := (by linarith : 0 < N + N₀).ne'
    field_simp [hN.ne', hsum]
  have h_w2 : Tendsto (fun N : ℝ => (N₀ * r₀) / (N + N₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have h_lim := (h_w1.mul hr).add h_w2
  rw [one_mul, add_zero] at h_lim
  exact h_lim.congr' (EventuallyEq.symm h_eq)

/-! ### 15.2 Proposition 1 Strict Bounds & Remark 2 Running Maximum (`prop:alpha`, `rem:envelope`) -/

/-- Proposition 1 (`prop:alpha`): for `α ∈ (0, 1)` and `ΔN/N > 0`, the discrete threshold
factor lies strictly between `0` and `α`. -/
theorem prop_alpha_discrete_pos_lt_continuous {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    0 < ((1 + x) ^ α - 1) / x ∧ ((1 + x) ^ α - 1) / x < α := by
  have h1x : 1 < 1 + x := by linarith
  have hpow_gt : 1 < (1 + x) ^ α := Real.one_lt_rpow h1x hα0
  refine ⟨div_pos (sub_pos.mpr hpow_gt) hx, ?_⟩
  let f : ℝ → ℝ := fun t => (1 + t) ^ α
  let f' : ℝ → ℝ := fun t => α * (1 + t) ^ (α - 1)
  have hf_cont : ContinuousOn f (Icc 0 x) := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    exact ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hpos.ne')).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt f (f' t) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hd := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    simpa [f, f'] using hd.rpow_const (Or.inl hpos.ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx hf_cont hf_deriv
  have h1 : f 0 = 1 := by simp [f]
  have h2 : f x = (1 + x) ^ α := rfl
  rw [h2, h1, sub_zero] at hslope
  rw [← hslope]
  have hc1 : 1 < 1 + c := by linarith [hc.1]
  have hpow_lt : (1 + c) ^ (α - 1) < 1 := by
    simpa using Real.rpow_lt_one_of_one_lt_of_neg hc1 (sub_neg.mpr hα1)
  calc f' c = α * (1 + c) ^ (α - 1) := rfl
    _ < α * 1 := mul_lt_mul_of_pos_left hpow_lt hα0
    _ = α := mul_one α

/-- Proposition 1 (`prop:alpha`, Eq. 6): right-hand limit (`ΔN/N > 0`) Taylor remainder. -/
theorem prop_alpha_taylor_isBigO_nhdsGT (α : ℝ) :
    (fun x : ℝ => ((1 + x) ^ α - 1) / x - (α - α * (1 - α) / 2 * x))
      =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ 2) :=
  (prop_alpha_taylor_isBigO α).mono (nhdsWithin_mono 0 fun _ ht => (lt_of_lt_of_le ht le_rfl).ne')

/-- Remark 2 (`rem:envelope`): running maximum over qualifying season-end checkpoints dominates
every checkpoint score (in particular the career-end score). -/
theorem rem_envelope_ge_terminal {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (W N : ι → ℝ) (α : ℝ) {i : ι} (hi : i ∈ s) :
    Z_alpha (W i) (N i) α ≤ s.sup' hs (fun j => Z_alpha (W j) (N j) α) :=
  Finset.le_sup' (fun j => Z_alpha (W j) (N j) α) hi

/-- Remark 2 (`rem:envelope`): unlike `Z_α`, the running maximum `Z_α^*` depends on
season order and rewards early peaks (two 2-season careers with identical totals `(10, 200)`
but reversed order have identical terminal `Z_α` yet strictly different `Z_α^*` for `α > 0`). -/
theorem rem_envelope_order_dependent {α : ℝ} (hα : 0 < α) :
    let early_max := max (Z_alpha 10 100 α) (Z_alpha 10 200 α)
    let late_max := max (Z_alpha 0 100 α) (Z_alpha 10 200 α)
    Z_alpha (10 + 0) (100 + 100) α = Z_alpha (0 + 10) (100 + 100) α ∧
      late_max < early_max := by
  intro early_max late_max
  refine ⟨by norm_num, ?_⟩
  have hZ0 : Z_alpha 0 100 α = 0 := by simp [Z_alpha]
  have hZ10_200_pos : 0 < Z_alpha 10 200 α := by unfold Z_alpha; positivity
  have hpow : (100 : ℝ) ^ α < (200 : ℝ) ^ α :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) hα
  have hZ_lt : Z_alpha 10 200 α < Z_alpha 10 100 α := by
    unfold Z_alpha
    exact div_lt_div_of_pos_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) α) hpow
  have hlate : late_max = Z_alpha 10 200 α := by
    dsimp [late_max]
    rw [hZ0]
    exact max_eq_right hZ10_200_pos.le
  have hearly : early_max = Z_alpha 10 100 α := by
    dsimp [early_max]
    exact max_eq_left hZ_lt.le
  rw [hlate, hearly]
  exact hZ_lt

/-! ### 15.3 Proposition 2 Forecast Independence & Clipped Correlation Unimodality (Sec. 3.2) -/

section TargetScalingProb

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Section 3.2 (`sec:target`): under conditional independence of future rate `r_f` and
future exposure `N_f`, `log E[r_f N_f] = κ log W + (β - κ) log N + log(c₁ c₂)`. -/
theorem prop_target_forecast_indep_expectation (r_f N_f : Ω → ℝ)
    {W N c₁ c₂ κ β : ℝ} (hW : 0 < W) (hN : 0 < N) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hindep : IndepFun r_f N_f μ)
    (hr_meas : AEStronglyMeasurable r_f μ) (hN_meas : AEStronglyMeasurable N_f μ)
    (hr_mean : ∫ ω, r_f ω ∂μ = c₁ * (W / N) ^ κ)
    (hN_mean : ∫ ω, N_f ω ∂μ = c₂ * N ^ β) :
    ∫ ω, r_f ω * N_f ω ∂μ = c₁ * (W / N) ^ κ * (c₂ * N ^ β) ∧
      Real.log (∫ ω, r_f ω * N_f ω ∂μ) =
        κ * Real.log W + (β - κ) * Real.log N + Real.log (c₁ * c₂) := by
  have hint : ∫ ω, r_f ω * N_f ω ∂μ = c₁ * (W / N) ^ κ * (c₂ * N ^ β) := by
    rw [hindep.integral_fun_mul_eq_mul_integral hr_meas hN_meas]
    change (∫ ω, r_f ω ∂μ) * (∫ ω, N_f ω ∂μ) = _
    rw [hr_mean, hN_mean]
  refine ⟨hint, ?_⟩
  rw [hint]
  exact prop_target_forecast_log hW hN hc₁ hc₂

end TargetScalingProb

section TargetClippedMax

open scoped RealInnerProductSpace

private lemma noncollinear_quad_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Z : E} (hnc : 0 < ‖X‖ ^ 2 * ‖Z‖ ^ 2 - ⟪X, Z⟫ ^ 2) (α : ℝ) :
    0 < ‖X‖ ^ 2 - 2 * α * ⟪X, Z⟫ + α ^ 2 * ‖Z‖ ^ 2 := by
  have hZpos : 0 < ‖Z‖ ^ 2 := by
    have hmul : 0 < ‖X‖ ^ 2 * ‖Z‖ ^ 2 := by linarith [sq_nonneg ⟪X, Z⟫]
    rcases (mul_pos_iff.mp hmul) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · exact absurd h2 (not_lt.mpr (sq_nonneg _))
  have hid : ‖Z‖ ^ 2 * (‖X‖ ^ 2 - 2 * α * ⟪X, Z⟫ + α ^ 2 * ‖Z‖ ^ 2) =
      (α * ‖Z‖ ^ 2 - ⟪X, Z⟫) ^ 2 + (‖X‖ ^ 2 * ‖Z‖ ^ 2 - ⟪X, Z⟫ ^ 2) := by ring
  have hrhs : 0 < (α * ‖Z‖ ^ 2 - ⟪X, Z⟫) ^ 2 + (‖X‖ ^ 2 * ‖Z‖ ^ 2 - ⟪X, Z⟫ ^ 2) := by
    linarith [sq_nonneg (α * ‖Z‖ ^ 2 - ⟪X, Z⟫)]
  have hmul_pos : 0 < ‖Z‖ ^ 2 * (‖X‖ ^ 2 - 2 * α * ⟪X, Z⟫ + α ^ 2 * ‖Z‖ ^ 2) := by
    rw [hid]; exact hrhs
  exact (mul_pos_iff_of_pos_left hZpos).mp hmul_pos

/-- Section 3.2 (`sec:target`): for non-collinear centered log-`W` and log-`N` vectors
`X, Z` and target direction `κ • (X - α* • Z)` (`κ > 0`), the cosine correlation
`⟪X - α • Z, T⟫ / (‖X - α • Z‖ * ‖T‖)` is strictly unimodal about `α*` (strictly increasing on
`(-∞, α*]`, strictly decreasing on `[α*, ∞)`), attains `1` uniquely at `α*`, and on `[0, 1]`
is uniquely maximized at the clipped exponent `max 0 (min 1 α*)`. -/
theorem prop_target_corr_unimodal_clipped_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X Z : E}
    (hnc : 0 < ‖X‖ ^ 2 * ‖Z‖ ^ 2 - ⟪X, Z⟫ ^ 2) {κ α_star : ℝ} (hκ : 0 < κ) :
    let T : E := κ • (X - α_star • Z)
    let corr : ℝ → ℝ := fun α => ⟪X - α • Z, T⟫ / (‖X - α • Z‖ * ‖T‖)
    StrictMonoOn corr (Iic α_star) ∧
    StrictAntiOn corr (Ici α_star) ∧
    corr α_star = 1 ∧
    (∀ α : ℝ, α ≠ α_star → corr α < 1) ∧
    (let α_clip := max (0 : ℝ) (min (1 : ℝ) α_star)
     α_clip ∈ Icc (0 : ℝ) 1 ∧ ∀ α ∈ Icc (0 : ℝ) 1, α ≠ α_clip → corr α < corr α_clip) := by
  intro T corr
  set A : ℝ := ‖X‖ ^ 2
  set B : ℝ := ⟪X, Z⟫
  set C : ℝ := ‖Z‖ ^ 2
  set D : ℝ := A * C - B ^ 2
  have hD : 0 < D := hnc
  have hv_pos : ∀ α : ℝ, 0 < A - 2 * α * B + α ^ 2 * C := fun α => noncollinear_quad_pos hnc α
  have hZX : ⟪Z, X⟫ = B := real_inner_comm X Z
  have hnorm_sq : ∀ α : ℝ, ‖X - α • Z‖ ^ 2 = A - 2 * α * B + α ^ 2 * C := by
    intro α
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    change ‖X‖ ^ 2 - 2 * (α * ⟪X, Z⟫) + α ^ 2 * ‖Z‖ ^ 2 = A - 2 * α * B + α ^ 2 * C
    simp only [A, B, C]
    ring
  have hnorm_pos : ∀ α : ℝ, 0 < ‖X - α • Z‖ := fun α => by
    have hsq := hnorm_sq α
    have hpos := hv_pos α
    rw [← hsq] at hpos
    exact (sq_pos_iff.mp hpos |> abs_pos.mpr |> fun h => by rwa [abs_of_nonneg (norm_nonneg _)] at h)
  have hTnorm : 0 < ‖T‖ := by
    dsimp [T]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
    exact mul_pos hκ (hnorm_pos α_star)
  have hinner_eq : ∀ α : ℝ, ⟪X - α • Z, T⟫ = κ * (A - (α + α_star) * B + α * α_star * C) := by
    intro α
    dsimp [T]
    rw [real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [show ⟪Z, X⟫ = B from hZX, show ⟪X, Z⟫ = B from rfl]
    simp only [A, C]
    ring
  let g : ℝ → ℝ := fun α => (A - (α + α_star) * B + α * α_star * C) / Real.sqrt (A - 2 * α * B + α ^ 2 * C)
  have hcorr_eq : ∀ α : ℝ, corr α = (κ / ‖T‖) * g α := by
    intro α
    dsimp [corr, g]
    rw [hinner_eq α, ← Real.sqrt_sq (norm_nonneg (X - α • Z)), hnorm_sq α]
    ring
  have hg_deriv : ∀ α : ℝ, HasDerivAt g
      ((α_star - α) * D / ((A - 2 * α * B + α ^ 2 * C) * Real.sqrt (A - 2 * α * B + α ^ 2 * C))) α := by
    intro α
    let u : ℝ → ℝ := fun t => A - (t + α_star) * B + t * α_star * C
    let v : ℝ → ℝ := fun t => A - 2 * t * B + t ^ 2 * C
    have hu : HasDerivAt u (-B + α_star * C) α := by
      have h1 : HasDerivAt (fun t : ℝ => A - (t + α_star) * B) (-B) α := by
        have ht := ((hasDerivAt_id α).add_const α_star).mul_const B
        simpa using (hasDerivAt_const α A).sub ht
      have h2 : HasDerivAt (fun t : ℝ => t * α_star * C) (α_star * C) α := by
        simpa [mul_assoc] using (hasDerivAt_id α).mul_const (α_star * C)
      convert h1.add h2 using 1
    have hv : HasDerivAt v (-2 * B + 2 * α * C) α := by
      have h1 : HasDerivAt (fun t : ℝ => A - 2 * t * B) (-2 * B) α := by
        have ht : HasDerivAt (fun t : ℝ => 2 * t * B) (2 * B) α := by
          convert ((hasDerivAt_id α).const_mul 2).mul_const B using 1
          ring
        simpa using (hasDerivAt_const α A).sub ht
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * C) (2 * α * C) α := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * α) α := by
          simpa using (hasDerivAt_id α).pow 2
        simpa using hsq.mul_const C
      convert h1.add h2 using 1
    have hv_ne : v α ≠ 0 := (hv_pos α).ne'
    have hsqrt_v : HasDerivAt (fun t : ℝ => Real.sqrt (v t))
        ((-2 * B + 2 * α * C) / (2 * Real.sqrt (v α))) α := hv.sqrt hv_ne
    have hs_ne : Real.sqrt (v α) ≠ 0 := (Real.sqrt_pos.mpr (hv_pos α)).ne'
    have hdiv := hu.div hsqrt_v hs_ne
    have hderiv_eq :
        ((-B + α_star * C) * Real.sqrt (v α) - u α * ((-2 * B + 2 * α * C) / (2 * Real.sqrt (v α)))) /
          Real.sqrt (v α) ^ 2 =
        (α_star - α) * D / ((A - 2 * α * B + α ^ 2 * C) * Real.sqrt (A - 2 * α * B + α ^ 2 * C)) := by
      have hsq2 : Real.sqrt (v α) ^ 2 = v α := Real.sq_sqrt (hv_pos α).le
      have hmul :
          ((-B + α_star * C) * Real.sqrt (v α) - u α * ((-2 * B + 2 * α * C) / (2 * Real.sqrt (v α)))) /
            Real.sqrt (v α) ^ 2 =
          (((-B + α_star * C) * Real.sqrt (v α) ^ 2 - u α * (-B + α * C)) /
            (Real.sqrt (v α) ^ 2 * Real.sqrt (v α))) := by
        field_simp [hs_ne]
      rw [hmul, hsq2]
      dsimp [u, v, D]
      have hid : (-B + α_star * C) * (A - 2 * α * B + α ^ 2 * C) -
          (A - (α + α_star) * B + α * α_star * C) * (-B + α * C) =
          (α_star - α) * (A * C - B ^ 2) := by ring
      rw [hid]
    rw [← hderiv_eq]
    exact hdiv
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun α => (hg_deriv α).continuousAt
  have hg_mono : StrictMonoOn g (Iic α_star) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun α =>
        (α_star - α) * D / ((A - 2 * α * B + α ^ 2 * C) * Real.sqrt (A - 2 * α * B + α ^ 2 * C)))
      (convex_Iic α_star) hg_cont.continuousOn ?_ ?_
    · intro α hα
      rw [interior_Iic] at hα
      exact (hg_deriv α).hasDerivWithinAt
    · intro α hα
      rw [interior_Iic] at hα
      have hdiff : 0 < α_star - α := sub_pos.mpr hα
      exact div_pos (mul_pos hdiff hD) (mul_pos (hv_pos α) (Real.sqrt_pos.mpr (hv_pos α)))
  have hg_anti : StrictAntiOn g (Ici α_star) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun α =>
        (α_star - α) * D / ((A - 2 * α * B + α ^ 2 * C) * Real.sqrt (A - 2 * α * B + α ^ 2 * C)))
      (convex_Ici α_star) hg_cont.continuousOn ?_ ?_
    · intro α hα
      rw [interior_Ici] at hα
      exact (hg_deriv α).hasDerivWithinAt
    · intro α hα
      rw [interior_Ici] at hα
      have hdiff : α_star - α < 0 := sub_neg.mpr hα
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdiff hD)
        (mul_pos (hv_pos α) (Real.sqrt_pos.mpr (hv_pos α)))
  have hcorr_mono : StrictMonoOn corr (Iic α_star) := by
    intro a ha b hb hab
    rw [hcorr_eq a, hcorr_eq b]
    exact mul_lt_mul_of_pos_left (hg_mono ha hb hab) (div_pos hκ hTnorm)
  have hcorr_anti : StrictAntiOn corr (Ici α_star) := by
    intro a ha b hb hab
    rw [hcorr_eq a, hcorr_eq b]
    exact mul_lt_mul_of_pos_left (hg_anti ha hb hab) (div_pos hκ hTnorm)
  have h_at_star : corr α_star = 1 := by
    dsimp [corr, T]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
    have hn : ‖X - α_star • Z‖ ≠ 0 := (hnorm_pos α_star).ne'
    field_simp [hκ.ne', hn]
  have h_lt_star : ∀ α : ℝ, α ≠ α_star → corr α < 1 := by
    intro α hne
    rw [← h_at_star]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcorr_mono hlt.le Set.right_mem_Iic hlt
    · exact hcorr_anti Set.left_mem_Ici hgt.le hgt
  refine ⟨hcorr_mono, hcorr_anti, h_at_star, h_lt_star, ?_⟩
  intro α_clip
  have hclip_mem : α_clip ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨hclip_mem, fun α hα hne => ?_⟩
  rcases le_total α_star 0 with hle0 | hge0
  · have hclip0 : α_clip = 0 := by
      dsimp [α_clip]
      have hmin : min (1 : ℝ) α_star = α_star := min_eq_right (by linarith)
      rw [hmin, max_eq_left hle0]
    rw [hclip0] at hne ⊢
    have hα_pos : 0 < α := lt_of_le_of_ne hα.1 hne.symm
    exact hcorr_anti hle0 (hle0.trans hα.1) hα_pos
  · rcases le_total α_star 1 with hle1 | hge1
    · have hclip_star : α_clip = α_star := by
        dsimp [α_clip]
        rw [min_eq_right hle1, max_eq_right hge0]
      rw [hclip_star] at hne ⊢
      rw [h_at_star]
      exact h_lt_star α hne
    · have hclip1 : α_clip = 1 := by
        dsimp [α_clip]
        rw [min_eq_left hge1]
        norm_num
      rw [hclip1] at hne ⊢
      have hα_lt1 : α < 1 := lt_of_le_of_ne hα.2 hne
      exact hcorr_mono (hα.2.trans hge1) hge1 hα_lt1

end TargetClippedMax

/-! ### 15.4 Proposition 3 Discrete `N`, Noise Boundary, & OLS Varying-Rate Bias (Sec. 3.3) -/

section FrequentistExt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Proposition 3(b) (`prop:frequentist`): homoscedasticity over integer exposure counts
`N ≥ 1` already forces `α = 1/2`. -/
theorem prop_frequentist_part_b_nat {σ α : ℝ} (hσ : 0 < σ) :
    (∀ N₁ N₂ : ℕ, 1 ≤ N₁ → 1 ≤ N₂ →
      σ * (N₁ : ℝ) ^ ((1 / 2 : ℝ) - α) = σ * (N₂ : ℝ) ^ ((1 / 2 : ℝ) - α)) ↔ α = 1 / 2 := by
  constructor
  · intro h
    have heq := h 2 1 (by omega) (by omega)
    simp only [Nat.cast_ofNat, Nat.cast_one, Real.one_rpow, mul_one] at heq
    rw [← mul_one σ, mul_assoc, one_mul, mul_left_cancel_iff_of_pos hσ] at heq
    by_contra hne
    have hexp : (1 / 2 : ℝ) - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rcases lt_or_gt_of_ne hexp with hlt | hgt
    · have : (2 : ℝ) ^ ((1 / 2 : ℝ) - α) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
      rw [Real.rpow_zero] at this
      linarith
    · have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) - α) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgt
      rw [Real.rpow_zero] at this
      linarith
  · rintro rfl N₁ N₂ _ _
    simp

/-- Section 3.3 (`sec:zstat`): for ANY proportionality constant `c > 0`, if
`SD(W) = c n^α` with `α < 1/2`, then for sufficiently large `n`, negative pairwise covariance
`Cov(w_i, w_j) < 0` is required. -/
theorem prop_frequentist_sub_sqrt_sd_general_const {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Ω → ℝ)
    {c σ α : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hα : α < 1 / 2)
    (hlarge : (c / σ) ^ (2 / (1 - 2 * α)) < (n : ℝ))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hsd : Real.sqrt (variance (fun ω => ∑ i, w i ω) μ) = c * (n : ℝ) ^ α) :
    ∃ i j, i ≠ j ∧ cov[w i, w j; μ] < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h12α : 0 < 1 - 2 * α := by linarith
  have hvar_eq : variance (fun ω => ∑ i, w i ω) μ = c ^ 2 * (n : ℝ) ^ (2 * α) := by
    have hsq := congrArg (· ^ 2) hsd
    dsimp only at hsq
    rw [Real.sq_sqrt (variance_nonneg _ _), mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2,
        ← Real.rpow_mul hn_pos.le] at hsq
    rw [show α * ((2 : ℕ) : ℝ) = 2 * α by ring] at hsq
    exact hsq
  have hpow_lt : (c / σ) ^ (2 : ℝ) < (n : ℝ) ^ (1 - 2 * α) := by
    have hr := Real.rpow_lt_rpow (by positivity) hlarge h12α
    rw [← Real.rpow_mul (div_pos hc hσ).le] at hr
    have hexp : 2 / (1 - 2 * α) * (1 - 2 * α) = 2 := by field_simp [h12α.ne']
    rwa [hexp] at hr
  have hlt : variance (fun ω => ∑ i, w i ω) μ < (n : ℝ) * σ ^ 2 := by
    rw [hvar_eq]
    rw [Real.rpow_two, div_pow, div_lt_iff₀ (sq_pos_of_pos hσ)] at hpow_lt
    have hmul := mul_lt_mul_of_pos_right hpow_lt (Real.rpow_pos_of_pos hn_pos (2 * α))
    have hn_split : (n : ℝ) ^ (1 - 2 * α) * (n : ℝ) ^ (2 * α) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    calc c ^ 2 * (n : ℝ) ^ (2 * α)
        < σ ^ 2 * (n : ℝ) ^ (1 - 2 * α) * (n : ℝ) ^ (2 * α) := by
          linarith [hmul]
      _ = σ ^ 2 * ((n : ℝ) ^ (1 - 2 * α) * (n : ℝ) ^ (2 * α)) := by ring
      _ = (n : ℝ) * σ ^ 2 := by rw [hn_split]; ring
  exact prop_frequentist_sublinear_var_exists_neg_cov w hL2 hvar hlt

/-- Section 3.3 (`sec:zstat`): when true per-event rates `r_j` vary across seasons,
the constant-rate OLS residual sum of squares absorbs the rate dispersion
`(1 / N_tot) ∑_{j<k} N_j N_k (r_j - r_k)^2 ≥ 0`, estimating `σ^2` conservatively
(strictly upward whenever rates are not constant). -/
theorem ols_rss_varying_rate_bias {m : ℕ} (hm : 0 < m) (W : Fin m → Ω → ℝ) (N r : Fin m → ℝ)
    {σ : ℝ} (hN : ∀ j, 0 < N j)
    (hL2 : ∀ j, MemLp (W j) 2 μ)
    (hmean : ∀ j, ∫ ω, W j ω ∂μ = r j * N j)
    (hvar : ∀ j, variance (W j) μ = N j * σ ^ 2)
    (huncorr : ∀ j k, j ≠ k → cov[W j, W k; μ] = 0) :
    let RSS : Ω → ℝ := fun ω => ∑ j : Fin m, (W j ω / Real.sqrt (N j) -
        ((∑ i : Fin m, W i ω) / (∑ i : Fin m, N i)) * Real.sqrt (N j)) ^ 2
    let rate_disp : ℝ := (1 / ∑ i : Fin m, N i) *
        ∑ j : Fin m, ∑ k : Fin m with j < k, N j * N k * (r j - r k) ^ 2
    ∫ ω, RSS ω ∂μ = ((m : ℝ) - 1) * σ ^ 2 + rate_disp ∧
    ((m : ℝ) - 1) * σ ^ 2 ≤ ∫ ω, RSS ω ∂μ ∧
    ((∃ j k : Fin m, r j ≠ r k) → ((m : ℝ) - 1) * σ ^ 2 < ∫ ω, RSS ω ∂μ) := by
  intro RSS rate_disp
  let N_tot : ℝ := ∑ i : Fin m, N i
  have hN_tot_pos : 0 < N_tot := Finset.sum_pos (fun j _ => hN j)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hpt : ∀ ω : Ω,
      RSS ω = (∑ j : Fin m, W j ω ^ 2 / N j) - (∑ i : Fin m, W i ω) ^ 2 / N_tot := by
    intro ω
    exact ols_constant_rate_rss_eq_lagrange Finset.univ (fun j => W j ω) N
      (fun j _ => hN j) hN_tot_pos.ne'
  have hint_sq : ∀ j, Integrable (fun ω => W j ω ^ 2) μ := fun j => by
    simpa [pow_two] using (hL2 j).integrable_mul (hL2 j)
  have hint_term : ∀ j, Integrable (fun ω => W j ω ^ 2 / N j) μ :=
    fun j => (hint_sq j).div_const (N j)
  have hW_sum_L2 : MemLp (fun ω => ∑ i : Fin m, W i ω) 2 μ :=
    memLp_finset_sum Finset.univ (fun i _ => hL2 i)
  have hint_sum_sq : Integrable (fun ω => (∑ i : Fin m, W i ω) ^ 2 / N_tot) μ := by
    have hsq : Integrable (fun ω => (∑ i : Fin m, W i ω) ^ 2) μ := by
      simpa [pow_two] using hW_sum_L2.integrable_mul hW_sum_L2
    exact hsq.div_const N_tot
  have hE_RSS : ∫ ω, RSS ω ∂μ =
      (∑ j : Fin m, ∫ ω, W j ω ^ 2 / N j ∂μ) - ∫ ω, (∑ i : Fin m, W i ω) ^ 2 / N_tot ∂μ := by
    simp_rw [hpt]
    rw [integral_sub (integrable_finset_sum _ fun j _ => hint_term j) hint_sum_sq,
        integral_finset_sum _ fun j _ => hint_term j]
  have hE_term : ∀ j : Fin m, ∫ ω, W j ω ^ 2 / N j ∂μ = σ ^ 2 + (r j * N j) ^ 2 / N j := by
    intro j
    rw [integral_div, show ∫ ω, W j ω ^ 2 ∂μ = μ[W j ^ 2] from rfl]
    have hv := variance_eq_sub (hL2 j)
    have hsq : μ[W j ^ 2] = N j * σ ^ 2 + (r j * N j) ^ 2 := by
      rw [hvar j, show μ[W j] = r j * N j from hmean j] at hv
      linarith
    rw [hsq]
    field_simp [(hN j).ne']
  have hE_sum : ∫ ω, (∑ i : Fin m, W i ω) ∂μ = ∑ i : Fin m, r i * N i := by
    rw [integral_finset_sum _ fun i _ => (hL2 i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => hmean i
  have hV_sum : variance (fun ω => ∑ i : Fin m, W i ω) μ = N_tot * σ ^ 2 := by
    rw [variance_fun_sum hL2]
    have hinner : ∀ i : Fin m, ∑ k : Fin m, cov[W i, W k; μ] = N i * σ ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hL2 i).aemeasurable, hvar i]
      · intro k _ hki; exact huncorr i k hki.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    dsimp only [N_tot]
    rw [Finset.sum_mul]
  have hE_tot_term :
      ∫ ω, (∑ i : Fin m, W i ω) ^ 2 / N_tot ∂μ = σ ^ 2 + (∑ i : Fin m, r i * N i) ^ 2 / N_tot := by
    rw [integral_div]
    have hv := variance_eq_sub hW_sum_L2
    change variance (fun ω => ∑ i : Fin m, W i ω) μ =
        (∫ ω, (∑ i : Fin m, W i ω) ^ 2 ∂μ) - (∫ ω, (∑ i : Fin m, W i ω) ∂μ) ^ 2 at hv
    have hsq : ∫ ω, (∑ i : Fin m, W i ω) ^ 2 ∂μ =
        N_tot * σ ^ 2 + (∑ i : Fin m, r i * N i) ^ 2 := by
      rw [hV_sum, hE_sum] at hv
      linarith
    rw [hsq]
    field_simp [hN_tot_pos.ne']
  have hlag := rem_partition_ordered_pairs Finset.univ (fun j => r j * N j) N
    (fun j _ => hN j) hN_tot_pos
  have hrate_id :
      (∑ j : Fin m, (r j * N j) ^ 2 / N j) - (∑ i : Fin m, r i * N i) ^ 2 / N_tot = rate_disp := by
    rw [hlag]
    dsimp [rate_disp, N_tot]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hj : (r j * N j) / N j = r j := mul_div_cancel_right₀ _ (hN j).ne'
    have hk : (r k * N k) / N k = r k := mul_div_cancel_right₀ _ (hN k).ne'
    rw [hj, hk]
  have hEq : ∫ ω, RSS ω ∂μ = ((m : ℝ) - 1) * σ ^ 2 + rate_disp := by
    rw [hE_RSS]
    simp_rw [hE_term, hE_tot_term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
             Fintype.card_fin, nsmul_eq_mul]
    rw [← hrate_id]
    ring
  have hdisp_nn : 0 ≤ rate_disp := by
    dsimp [rate_disp]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (mul_nonneg (hN j).le (hN k).le) (sq_nonneg _)
  refine ⟨hEq, by linarith, fun ⟨j, k, hjkr⟩ => ?_⟩
  have hstrict_disp : 0 < rate_disp := by
    dsimp [rate_disp]
    refine mul_pos (one_div_pos.mpr hN_tot_pos) ?_
    let f : Fin m → Fin m → ℝ := fun a b => N a * N b * (r a - r b) ^ 2
    have hf_nn : ∀ a b : Fin m, 0 ≤ f a b := fun a b =>
      mul_nonneg (mul_nonneg (hN a).le (hN b).le) (sq_nonneg _)
    have hpair_le : ∀ a b : Fin m, a < b →
        f a b ≤ ∑ i : Fin m, ∑ l : Fin m with i < l, f i l := by
      intro a b hab
      have h1 : f a b ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin m => a < l), f a l :=
        Finset.single_le_sum (fun l _ => hf_nn a l) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
      have h2 : (∑ l ∈ Finset.univ.filter (fun l : Fin m => a < l), f a l) ≤
          ∑ i : Fin m, ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), f i l :=
        Finset.single_le_sum
          (f := fun i => ∑ l ∈ Finset.univ.filter (fun l : Fin m => i < l), f i l)
          (fun i _ => Finset.sum_nonneg fun l _ => hf_nn i l) (Finset.mem_univ a)
      exact h1.trans h2
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hterm_pos : 0 < f j k :=
        mul_pos (mul_pos (hN j) (hN k)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hjkr))
      exact hterm_pos.trans_le (hpair_le j k hjk)
    · exact absurd rfl hjkr
    · have hterm_pos : 0 < f k j :=
        mul_pos (mul_pos (hN k) (hN j)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hjkr.symm))
      exact hterm_pos.trans_le (hpair_le k j hkj)
  linarith

/-- Section 3.3 (`sec:zstat`): pooling residual sums of squares divided by total degrees
of freedom across players estimates `σ^2` conservatively whenever each player's expected RSS
is at least `(m_p - 1) σ^2`. -/
theorem ols_pooled_rss_conservative {ι : Type*} (P : Finset ι) (m : ι → ℕ) (E_RSS : ι → ℝ)
    {σ : ℝ} (hdf : 0 < ∑ p ∈ P, ((m p : ℝ) - 1))
    (hge : ∀ p ∈ P, ((m p : ℝ) - 1) * σ ^ 2 ≤ E_RSS p) :
    σ ^ 2 ≤ (∑ p ∈ P, E_RSS p) / (∑ p ∈ P, ((m p : ℝ) - 1)) ∧
    ((∃ p ∈ P, ((m p : ℝ) - 1) * σ ^ 2 < E_RSS p) →
      σ ^ 2 < (∑ p ∈ P, E_RSS p) / (∑ p ∈ P, ((m p : ℝ) - 1))) := by
  have hsum_le : (∑ p ∈ P, ((m p : ℝ) - 1)) * σ ^ 2 ≤ ∑ p ∈ P, E_RSS p := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hge
  refine ⟨(le_div_iff₀ hdf).mpr (by linarith), fun ⟨p0, hp0, hlt⟩ => ?_⟩
  rw [lt_div_iff₀ hdf]
  have hsum_lt : (∑ p ∈ P, ((m p : ℝ) - 1)) * σ ^ 2 < ∑ p ∈ P, E_RSS p := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum hge ⟨p0, hp0, hlt⟩
  linarith

end FrequentistExt

/-! ### 15.5 Season Value Ratios, Convexity Growth, & Cross-Role Scaling (Sec. 3.4, 4, 5.3) -/

/-- Section 3.4 (`sec:value`): general comparison between event-form `Z_α(W, E*S)` and
season-form `W / S^α`, showing the relative premium `(E₂ / E₁)^α` increases with `α` for `E₁ < E₂`. -/
theorem prop_gamma_season_vs_event_general_ratio {W₁ S₁ E₁ W₂ S₂ E₂ α : ℝ}
    (hS₁ : 0 < S₁) (hE₁ : 0 < E₁) (hS₂ : 0 < S₂) (hE₂ : 0 < E₂) (hW₂ : W₂ ≠ 0) :
    Z_alpha W₁ (E₁ * S₁) α / Z_alpha W₂ (E₂ * S₂) α =
      ((W₁ / S₁ ^ α) / (W₂ / S₂ ^ α)) * (E₂ / E₁) ^ α := by
  unfold Z_alpha
  rw [Real.mul_rpow hE₁.le hS₁.le, Real.mul_rpow hE₂.le hS₂.le, Real.div_rpow hE₂.le hE₁.le]
  have hS1p : S₁ ^ α ≠ 0 := (Real.rpow_pos_of_pos hS₁ α).ne'
  have hS2p : S₂ ^ α ≠ 0 := (Real.rpow_pos_of_pos hS₂ α).ne'
  have hE1p : E₁ ^ α ≠ 0 := (Real.rpow_pos_of_pos hE₁ α).ne'
  have hE2p : E₂ ^ α ≠ 0 := (Real.rpow_pos_of_pos hE₂ α).ne'
  field_simp [hS1p, hS2p, hE1p, hE2p, hW₂]

theorem prop_gamma_short_season_bonus_strictMono {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hlt : E₁ < E₂) :
    StrictMono (fun α : ℝ => (E₂ / E₁) ^ α) :=
  fun _ _ hα => Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hE₁).mpr hlt) hα

/-- Sections 1, 3.4, & 4: doubling seasonal WAR scales value by `2^γ`,
equal to `4` at `α = 1/2` (`γ = 2`) and lying in `(2.37, 2.39)` (≈ `2.4`) at `α = 1/5` (`γ = 5/4`). -/
theorem season_value_double_ratio {s γ : ℝ} (hs : 0 < s) :
    (2 * s) ^ γ / s ^ γ = (2 : ℝ) ^ γ := by
  rw [Real.mul_rpow (by norm_num) hs.le]
  have hsγ : s ^ γ ≠ 0 := (Real.rpow_pos_of_pos hs γ).ne'
  field_simp [hsγ]

theorem season_value_double_benchmarks :
    (2 : ℝ) ^ gamma (1 / 2) = 4 ∧
      (237 / 100 : ℝ) < (2 : ℝ) ^ gamma (1 / 5) ∧ (2 : ℝ) ^ gamma (1 / 5) < (239 / 100 : ℝ) := by
  have hg_half : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hg_fifth : gamma (1 / 5 : ℝ) = 5 / 4 := by unfold gamma; norm_num
  refine ⟨by rw [hg_half]; norm_num, ?_, ?_⟩
  · rw [hg_fifth]
    have hpow : ((237 / 100 : ℝ) ^ (4 : ℕ)) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) < 1 / 4)
    have h1 : ((237 / 100 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 237 / 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h1, h2] at hr
  · rw [hg_fifth]
    have hpow : (2 : ℝ) ^ (5 : ℕ) < (239 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) < 1 / 4)
    have h1 : ((239 / 100 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 239 / 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h1, h2] at hr

/-- Section 4 (`sec:gamma`): in the exponential/low-probability regime `g(s) = c (e^{bs} - 1)`
with `c, b > 0`, the log-log slope (local convexity exponent) `s g'(s)/g(s)` strictly rises with `s`. -/
theorem exp_gain_elasticity_strictMono {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    StrictMonoOn (fun s : ℝ => s * (c * b * Real.exp (b * s)) / (c * (Real.exp (b * s) - 1)))
      (Ioi 0) := by
  let q : ℝ → ℝ := fun s => (b * s * Real.exp (b * s)) / (Real.exp (b * s) - 1)
  have h_eq : ∀ s ∈ Ioi (0 : ℝ),
      s * (c * b * Real.exp (b * s)) / (c * (Real.exp (b * s) - 1)) = q s := by
    intro s _
    dsimp [q]
    field_simp [hc.ne']
  have h_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt q
        (b * Real.exp (b * s) * (Real.exp (b * s) - 1 - b * s) / (Real.exp (b * s) - 1) ^ 2) s := by
    intro s (hs : 0 < s)
    have hden : Real.exp (b * s) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hs))).ne'
    have hbs : HasDerivAt (fun t : ℝ => b * t) b s := by
      simpa using (hasDerivAt_id s).const_mul b
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (b * t)) (Real.exp (b * s) * b) s :=
      (Real.hasDerivAt_exp (b * s)).comp s hbs
    have hnum : HasDerivAt (fun t : ℝ => b * t * Real.exp (b * t))
        (b * Real.exp (b * s) + (b * s) * (Real.exp (b * s) * b)) s :=
      hbs.mul hexp
    have hden_d : HasDerivAt (fun t : ℝ => Real.exp (b * t) - 1) (Real.exp (b * s) * b) s :=
      hexp.sub_const 1
    convert hnum.div hden_d hden using 1
    ring
  have hq_mono : StrictMonoOn q (Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (0 : ℝ))
      (f' := fun s => b * Real.exp (b * s) * (Real.exp (b * s) - 1 - b * s) /
        (Real.exp (b * s) - 1) ^ 2)
      (fun s hs => (h_deriv s hs).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Ioi] at hs
      exact (h_deriv s hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      have hpos : 0 < b * s := mul_pos hb hs
      have hexp_gt : b * s + 1 < Real.exp (b * s) := Real.add_one_lt_exp hpos.ne'
      have hdiff_pos : 0 < Real.exp (b * s) - 1 - b * s := by linarith
      have hden_pos : 0 < (Real.exp (b * s) - 1) ^ 2 :=
        sq_pos_of_ne_zero (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
      exact div_pos (mul_pos (mul_pos hb (Real.exp_pos _)) hdiff_pos) hden_pos
  intro a ha b' hb' hab
  dsimp only
  rw [h_eq a ha, h_eq b' hb']
  exact hq_mono ha hb' hab

/-- Section 5.3 (`sec:hof`) & Remark 4 (`rem:mvp`): changing `α` shifts the relative
pitcher-to-hitter score ratio by `(N_H / N_P)^(α₂ - α₁)`, shrinking pitcher scores relative to
hitters when `N_H < N_P` and `α` increases. -/
theorem cross_role_ratio_scaling {W_P N_P W_H N_H α₁ α₂ : ℝ}
    (hN_P : 0 < N_P) (hN_H : 0 < N_H) (hW_H : W_H ≠ 0) :
    Z_alpha W_P N_P α₂ / Z_alpha W_H N_H α₂ =
      (N_H / N_P) ^ (α₂ - α₁) * (Z_alpha W_P N_P α₁ / Z_alpha W_H N_H α₁) := by
  unfold Z_alpha
  rw [Real.div_rpow hN_H.le hN_P.le, Real.rpow_sub hN_H, Real.rpow_sub hN_P]
  have h1 : N_P ^ α₁ ≠ 0 := (Real.rpow_pos_of_pos hN_P _).ne'
  have h2 : N_P ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos hN_P _).ne'
  have h3 : N_H ^ α₁ ≠ 0 := (Real.rpow_pos_of_pos hN_H _).ne'
  have h4 : N_H ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos hN_H _).ne'
  field_simp [h1, h2, h3, h4, hW_H]

/-! ### 15.6 Two-Way Symmetry, Negative Penalty, Regularity Details, & Null Calibration -/

lemma signedPow_neg_left (x p : ℝ) : signedPow (-x) p = -signedPow x p := by
  unfold signedPow
  rw [Real.sign_neg, abs_neg]
  ring

/-- Definition 1 (`def:twoway`): odd symmetry `Z_{α,2D}(-W₁, N₁, -W₂, N₂) = -Z_{α,2D}(W₁, N₁, W₂, N₂)`. -/
theorem Z_twoway_odd_symm (W₁ N₁ W₂ N₂ α : ℝ) :
    Z_twoway (-W₁) N₁ (-W₂) N₂ α = -Z_twoway W₁ N₁ W₂ N₂ α := by
  have hI : I_twoway (-W₁) N₁ (-W₂) N₂ α = -I_twoway W₁ N₁ W₂ N₂ α := by
    unfold I_twoway
    rw [signedPow_neg_left, signedPow_neg_left]
    ring
  unfold Z_twoway
  rw [hI, signedPow_neg_left]

/-- Proposition 5 (`prop:lagrange`) & Appendix E (`app:radon`): when both coordinates are
non-positive (`W₁, W₂ ≤ 0`), `Z_{α,2D} ≤ Z_{α,pool} ≤ 0` for EVERY `α ∈ [0, 1)`, with equality
for `α > 0` if and only if the two rates coincide. -/
theorem twoway_both_nonpos_le_zpool {W₁ N₁ W₂ N₂ α : ℝ}
    (hW₁ : W₁ ≤ 0) (hW₂ : W₂ ≤ 0) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (h0 : 0 ≤ α) (h1 : α < 1) :
    Z_twoway W₁ N₁ W₂ N₂ α ≤ Z_pool W₁ N₁ W₂ N₂ α ∧ Z_pool W₁ N₁ W₂ N₂ α ≤ 0 := by
  have hpos := twoway_ge_zpool_all_alpha (neg_nonneg.mpr hW₁) (neg_nonneg.mpr hW₂) hN₁ hN₂ h0 h1
  have htw : Z_twoway (-W₁) N₁ (-W₂) N₂ α = -Z_twoway W₁ N₁ W₂ N₂ α := Z_twoway_odd_symm W₁ N₁ W₂ N₂ α
  have hpl : Z_pool (-W₁) N₁ (-W₂) N₂ α = -Z_pool W₁ N₁ W₂ N₂ α := by
    unfold Z_pool; ring
  rw [htw, hpl] at hpos
  have hpl_nn : Z_pool W₁ N₁ W₂ N₂ α ≤ 0 := by
    unfold Z_pool
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos (add_pos hN₁ hN₂) α).le
  exact ⟨by linarith, hpl_nn⟩

theorem twoway_both_nonpos_eq_zpool_iff {W₁ N₁ W₂ N₂ α : ℝ}
    (hW₁ : W₁ ≤ 0) (hW₂ : W₂ ≤ 0) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (h0 : 0 < α) (h1 : α < 1) :
    Z_twoway W₁ N₁ W₂ N₂ α = Z_pool W₁ N₁ W₂ N₂ α ↔ W₁ / N₁ = W₂ / N₂ := by
  have heq := twoway_eq_zpool_iff (neg_nonneg.mpr hW₁) (neg_nonneg.mpr hW₂) hN₁ hN₂ h0 h1
  have htw : Z_twoway (-W₁) N₁ (-W₂) N₂ α = -Z_twoway W₁ N₁ W₂ N₂ α := Z_twoway_odd_symm W₁ N₁ W₂ N₂ α
  have hpl : Z_pool (-W₁) N₁ (-W₂) N₂ α = -Z_pool W₁ N₁ W₂ N₂ α := by
    unfold Z_pool; ring
  rw [htw, hpl, neg_inj] at heq
  rw [heq, neg_div, neg_div, neg_inj]

/-- Section 6.4 (`sec:twoway_empirical`): opposite-sign ratio formula when `W₁ > 0`, `W₂ ≤ 0`,
and `|Z₂| ≤ Z₁`: `Z_{α,2D} = Z₁ (1 - ρ^γ)^(1/γ)` where `ρ = (-Z₂)/Z₁`. -/
theorem twoway_opp_sign_ratio_exact {W₁ N₁ W₂ N₂ α : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hα : α < 1)
    (hW₁ : 0 < W₁) (hW₂ : W₂ ≤ 0)
    (hle : -Z_alpha W₂ N₂ α ≤ Z_alpha W₁ N₁ α) :
    let Z₁ := Z_alpha W₁ N₁ α
    let ρ := (-Z_alpha W₂ N₂ α) / Z₁
    Z_twoway W₁ N₁ W₂ N₂ α = Z₁ * (1 - ρ ^ gamma α) ^ (1 / gamma α) := by
  intro Z₁ ρ
  have hg : 0 < gamma α := gamma_pos hα
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  have hZ₁ : 0 < Z₁ := by dsimp [Z₁, Z_alpha]; positivity
  have hZ₂ : Z_alpha W₂ N₂ α ≤ 0 := by
    unfold Z_alpha
    exact div_nonpos_of_nonpos_of_nonneg hW₂ (Real.rpow_pos_of_pos hN₂ α).le
  have hmZ₂ : 0 ≤ -Z_alpha W₂ N₂ α := neg_nonneg.mpr hZ₂
  have hρ_nn : 0 ≤ ρ := div_nonneg hmZ₂ hZ₁.le
  have hρ_le : ρ ≤ 1 := (div_le_one hZ₁).mpr hle
  have hρ_pow_le : ρ ^ gamma α ≤ 1 := by
    simpa using Real.rpow_le_one hρ_nn hρ_le hg.le
  have hI : I_twoway W₁ N₁ W₂ N₂ α = Z₁ ^ gamma α - (-Z_alpha W₂ N₂ α) ^ gamma α := by
    unfold I_twoway
    rw [twoway_I_alt_form hN₁ hα, twoway_I_alt_form hN₂ hα, signedPow_nonneg hZ₁.le hg]
    rcases eq_or_lt_of_le hZ₂ with h0 | hneg
    · rw [h0, neg_zero, signedPow_zero_left hg, Real.zero_rpow hg.ne', sub_zero, add_zero]
    · rw [signedPow_neg hneg]; ring
  have hInn : 0 ≤ I_twoway W₁ N₁ W₂ N₂ α := by
    rw [hI, sub_nonneg]
    exact Real.rpow_le_rpow hmZ₂ hle hg.le
  have hfac : Z₁ ^ gamma α - (-Z_alpha W₂ N₂ α) ^ gamma α = Z₁ ^ gamma α * (1 - ρ ^ gamma α) := by
    dsimp [ρ]
    rw [Real.div_rpow hmZ₂ hZ₁.le]
    have hZ1γ : Z₁ ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos hZ₁ _).ne'
    field_simp [hZ1γ]
  unfold Z_twoway
  rw [signedPow_nonneg hInn hinv, hI, hfac,
      Real.mul_rpow (Real.rpow_pos_of_pos hZ₁ _).le (sub_nonneg.mpr hρ_pow_le),
      ← Real.rpow_mul hZ₁.le, mul_one_div_cancel hg.ne', Real.rpow_one]

/-- Section 6.4 (`sec:twoway_empirical`): for a fixed negative secondary ratio
`ρ ∈ (0, 1)`, `(1 - ρ^γ)^(1/γ)` strictly increases with `γ`, so smaller `γ` (such as `1.25`
vs. quadrature `2`) imposes a strictly larger fractional penalty `1 - (1 - ρ^γ)^(1/γ)`. -/
theorem neg_secondary_penalty_gamma_strictMono {ρ p q : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hp : 0 < p) (hpq : p < q) :
    (1 - ρ ^ p) ^ (1 / p) < (1 - ρ ^ q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans hpq
  have hpow_lt : ρ ^ q < ρ ^ p := Real.rpow_lt_rpow_of_exponent_gt hρ0 hρ1 hpq
  have hbase_lt : 1 - ρ ^ p < 1 - ρ ^ q := by linarith
  have hp_lt1 : ρ ^ p < 1 := Real.rpow_lt_one hρ0.le hρ1 hp
  have hbase_pos : 0 < 1 - ρ ^ p := by linarith
  have hq_pos : 0 < ρ ^ q := Real.rpow_pos_of_pos hρ0 q
  have hbase2_lt1 : 1 - ρ ^ q < 1 := by linarith
  have h1 : (1 - ρ ^ p) ^ (1 / p) < (1 - ρ ^ q) ^ (1 / p) :=
    Real.rpow_lt_rpow hbase_pos.le hbase_lt (one_div_pos.mpr hp)
  have hexp_lt : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp hpq
  have h2 : (1 - ρ ^ q) ^ (1 / p) < (1 - ρ ^ q) ^ (1 / q) :=
    Real.rpow_lt_rpow_of_exponent_gt (hbase_pos.trans hbase_lt) hbase2_lt1 hexp_lt
  exact h1.trans h2

/-- Section 6.4 & Appendix B: small-ratio asymptotic `(1 + u)^p - (1 + p u) = O(u^2)` as `u → 0`. -/
theorem one_add_rpow_first_order_isBigO (p : ℝ) :
    (fun u : ℝ => (1 + u) ^ p - (1 + p * u)) =O[𝓝 (0 : ℝ)] (fun u : ℝ => u ^ 2) := by
  have hbig := prop_alpha_taylor_isBigO p
  rw [Asymptotics.isBigO_iff] at hbig ⊢
  obtain ⟨c, hc⟩ := hbig
  refine ⟨max c 0 + |p * (1 - p) / 2|, ?_⟩
  rw [eventually_nhdsWithin_iff] at hc
  filter_upwards [hc, Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu hball
  have hu1 : |u| ≤ 1 := by
    have hd : dist u 0 < 1 := Metric.mem_ball.mp hball
    rw [Real.dist_eq, sub_zero] at hd
    exact hd.le
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hbound := hu hu0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sq] at hbound ⊢
    have hid : (1 + u) ^ p - (1 + p * u) =
        u * (((1 + u) ^ p - 1) / u - (p - p * (1 - p) / 2 * u)) - (p * (1 - p) / 2) * u ^ 2 := by
      field_simp [hu0]
      ring
    have hc_le : |((1 + u) ^ p - 1) / u - (p - p * (1 - p) / 2 * u)| ≤ max c 0 * u ^ 2 :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (sq_nonneg u))
    calc |(1 + u) ^ p - (1 + p * u)|
        ≤ |u * (((1 + u) ^ p - 1) / u - (p - p * (1 - p) / 2 * u))| + |(p * (1 - p) / 2) * u ^ 2| := by
          rw [hid]; exact abs_sub _ _
      _ = |u| * |((1 + u) ^ p - 1) / u - (p - p * (1 - p) / 2 * u)| + |p * (1 - p) / 2| * u ^ 2 := by
          rw [abs_mul, abs_mul, abs_sq]
      _ ≤ |u| * (max c 0 * u ^ 2) + |p * (1 - p) / 2| * u ^ 2 := by gcongr
      _ ≤ 1 * (max c 0 * u ^ 2) + |p * (1 - p) / 2| * u ^ 2 := by
          have hnn : 0 ≤ max c 0 * u ^ 2 := mul_nonneg (le_max_right c 0) (sq_nonneg u)
          nlinarith [hu1, hnn]
      _ = (max c 0 + |p * (1 - p) / 2|) * u ^ 2 := by ring

/-- Section 6.4 (`sec:twoway_empirical`): as `ρ → 0⁺`, `(1 + ρ^γ)^(1/γ) - (1 + ρ^γ / γ) = O(ρ^(2γ))`
and `(1 - ρ^γ)^(1/γ) - (1 - ρ^γ / γ) = O(ρ^(2γ))`. -/
theorem twoway_small_ratio_taylor {γ : ℝ} (hγ : 0 < γ) :
    (fun ρ : ℝ => (1 + ρ ^ γ) ^ (1 / γ) - (1 + (1 / γ) * ρ ^ γ))
      =O[𝓝[>] (0 : ℝ)] (fun ρ : ℝ => ρ ^ (2 * γ)) ∧
    (fun ρ : ℝ => (1 - ρ ^ γ) ^ (1 / γ) - (1 - (1 / γ) * ρ ^ γ))
      =O[𝓝[>] (0 : ℝ)] (fun ρ : ℝ => ρ ^ (2 * γ)) := by
  have h0 : Tendsto (fun ρ : ℝ => ρ ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun ρ : ℝ => ρ ^ γ) := continuous_id.rpow_const fun _ => Or.inr hγ.le
    simpa [Real.zero_rpow hγ.ne'] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hneg0 : Tendsto (fun ρ : ℝ => -(ρ ^ γ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using h0.neg
  have hbig := one_add_rpow_first_order_isBigO (1 / γ)
  have h1 : (fun ρ : ℝ => (1 + ρ ^ γ) ^ (1 / γ) - (1 + (1 / γ) * ρ ^ γ))
      =O[𝓝[>] (0 : ℝ)] (fun ρ : ℝ => (ρ ^ γ) ^ 2) := hbig.comp_tendsto h0
  have h2 : (fun ρ : ℝ => (1 - ρ ^ γ) ^ (1 / γ) - (1 - (1 / γ) * ρ ^ γ))
      =O[𝓝[>] (0 : ℝ)] (fun ρ : ℝ => (-(ρ ^ γ)) ^ 2) := by
    have hcomp := hbig.comp_tendsto hneg0
    refine hcomp.congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun ρ => ?_
    simp only [Function.comp_def, sub_eq_add_neg, mul_neg]
  have hsq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (ρ ^ γ) ^ 2 = ρ ^ (2 * γ) := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    rw [← Real.rpow_natCast (ρ ^ γ) 2, ← Real.rpow_mul hρ.le]
    ring_nf
  have hsq_neg : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (-(ρ ^ γ)) ^ 2 = ρ ^ (2 * γ) := by
    filter_upwards [hsq] with ρ hρ
    rw [neg_sq, hρ]
  refine ⟨h1.congr' EventuallyEq.rfl hsq, h2.congr' EventuallyEq.rfl hsq_neg⟩

/-- Appendix B (`app:twoway`): away from `0`, the second derivative of `signedPow x p`
is `sgn(x) * p * (p - 1) * |x|^(p - 2)`. -/
theorem signedPow_second_deriv_of_ne_zero {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => p * |t| ^ (p - 1))
      (Real.sign x * p * (p - 1) * |x| ^ (p - 2)) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun t : ℝ => p * |t| ^ (p - 1)) =ᶠ[𝓝 x] fun t => p * (-t) ^ (p - 1) :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun t ht => by dsimp only; rw [abs_of_neg ht]
    have hd1 : HasDerivAt (fun t : ℝ => -t) (-1) x := by simpa using (hasDerivAt_id x).neg
    have hd2 : HasDerivAt (fun u : ℝ => u ^ (p - 1)) ((p - 1) * (-x) ^ (p - 1 - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hneg).ne')
    have hcomp := (hd2.comp x hd1).const_mul p
    have heq : p * ((p - 1) * (-x) ^ (p - 1 - 1) * (-1)) =
        Real.sign x * p * (p - 1) * |x| ^ (p - 2) := by
      rw [Real.sign_of_neg hneg, abs_of_neg hneg, show p - 1 - 1 = p - 2 by ring]
      ring
    rw [heq] at hcomp
    exact hcomp.congr_of_eventuallyEq hev
  · have hev : (fun t : ℝ => p * |t| ^ (p - 1)) =ᶠ[𝓝 x] fun t => p * t ^ (p - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun t ht => by dsimp only; rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ => t ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp := hd.const_mul p
    have heq : p * ((p - 1) * x ^ (p - 1 - 1)) =
        Real.sign x * p * (p - 1) * |x| ^ (p - 2) := by
      rw [Real.sign_of_pos hpos, abs_of_pos hpos, show p - 1 - 1 = p - 2 by ring]
      ring
    rw [heq] at hcomp
    exact hcomp.congr_of_eventuallyEq hev

/-- Appendix B (`app:twoway`): for `α ∈ (0, 1)` and `w ≠ 0`, the second partial derivative
of `I_{α,pos}` with respect to `W_pos` equals `sgn(w) γ (γ - 1) |w|^(γ - 2) / PA^(γ - 1)`. -/
theorem I_twoway_second_deriv_of_ne_zero {PA W_pitch BF α w : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hw : w ≠ 0) :
    HasDerivAt (deriv (fun t => I_twoway t PA W_pitch BF α))
      (Real.sign w * gamma α * (gamma α - 1) * |w| ^ (gamma α - 2) / PA ^ (gamma α - 1)) w := by
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hderiv_eq : deriv (fun t => I_twoway t PA W_pitch BF α) =
      fun t => (gamma α * |t| ^ (gamma α - 1)) / PA ^ (gamma α - 1) := by
    ext t
    have hd : HasDerivAt (fun u => I_twoway u PA W_pitch BF α)
        (gamma α * |t| ^ (gamma α - 1) / PA ^ (gamma α - 1)) t := by
      unfold I_twoway
      exact ((signedPow_hasDerivAt hg1 t).div_const _).add_const _
    exact hd.deriv
  rw [hderiv_eq]
  exact (signedPow_second_deriv_of_ne_zero hw).div_const _

/-- Appendix B (`app:twoway`): for `α ∈ (0, 1/2)` (`1 < γ < 2`), the second derivative
of `I_{α,k}` diverges in magnitude to `+∞` as `W_k → 0` (`W_k ≠ 0`). -/
theorem I_twoway_second_deriv_diverges {PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (hhalf : α < 1 / 2) (hPA : 0 < PA) :
    Tendsto (fun w : ℝ => |deriv (deriv (fun t => I_twoway t PA W_pitch BF α)) w|)
      (𝓝[≠] 0) atTop := by
  have h1 : α < 1 := by linarith
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hg2 : gamma α < 2 := by
    unfold gamma
    rw [div_lt_iff₀ (sub_pos.mpr h1)]
    linarith
  have hc_pos : 0 < gamma α * (gamma α - 1) / PA ^ (gamma α - 1) := by
    exact div_pos (mul_pos (by linarith) (sub_pos.mpr hg1)) (Real.rpow_pos_of_pos hPA _)
  have hev : (fun w : ℝ => |deriv (deriv (fun t => I_twoway t PA W_pitch BF α)) w|) =ᶠ[𝓝[≠] 0]
      fun w => (gamma α * (gamma α - 1) / PA ^ (gamma α - 1)) * |w| ^ (-(2 - gamma α)) := by
    refine eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) => ?_
    dsimp only
    rw [(I_twoway_second_deriv_of_ne_zero h0 h1 hw).deriv]
    have hs : |Real.sign w| = 1 := by
      rcases lt_or_gt_of_ne hw with hn | hp
      · rw [Real.sign_of_neg hn]; norm_num
      · rw [Real.sign_of_pos hp]; norm_num
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hPA _), abs_mul, abs_mul, abs_mul, hs, one_mul,
        abs_of_pos (by linarith : 0 < gamma α), abs_of_pos (sub_pos.mpr hg1),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg w) _)]
    have hexp : gamma α - 2 = -(2 - gamma α) := by ring
    rw [hexp]
    ring
  have h_abs_tend : Tendsto (fun w : ℝ => |w|) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc := continuous_abs.continuousAt (x := (0 : ℝ))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) => abs_pos.mpr hw
  have hpow_tend : Tendsto (fun w : ℝ => |w| ^ (-(2 - gamma α))) (𝓝[≠] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -(2 - gamma α) < 0)).comp h_abs_tend
  exact (hpow_tend.const_mul_atTop hc_pos).congr' hev.symm

/-- Appendix B (`app:twoway`): at `α = 1/2` (`γ = 2`), the second derivative of `I_{1/2,k}`
has a jump discontinuity of `4 / PA` at `W_k = 0` (`+2 / PA` for `w > 0`, `-2 / PA` for `w < 0`). -/
theorem I_twoway_second_deriv_jump_at_half {PA W_pitch BF : ℝ} (hPA : 0 < PA) :
    (∀ w : ℝ, 0 < w → deriv (deriv (fun t => I_twoway t PA W_pitch BF (1 / 2))) w = 2 / PA) ∧
    (∀ w : ℝ, w < 0 → deriv (deriv (fun t => I_twoway t PA W_pitch BF (1 / 2))) w = -(2 / PA)) ∧
    2 / PA - (-(2 / PA)) = 4 / PA ∧ 0 < 4 / PA := by
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  refine ⟨fun w hw => ?_, fun w hw => ?_, by ring, div_pos (by norm_num) hPA⟩
  · rw [(I_twoway_second_deriv_of_ne_zero (by norm_num) (by norm_num) hw.ne').deriv,
        Real.sign_of_pos hw, hg]
    norm_num
  · rw [(I_twoway_second_deriv_of_ne_zero (by norm_num) (by norm_num) hw.ne).deriv,
        Real.sign_of_neg hw, hg]
    norm_num
    ring

/-- Appendix B (`app:twoway`): a single-event secondary sample `(W₂, 1)` shifts an
unweighted sum `Z₁ + Z₂` by `W₂` (independent of `N₁`), whereas `Z_pool` shifts by at most
`W₂ / √(N₁ + 1)`. -/
theorem unweighted_single_event_shift (W₁ N₁ W₂ : ℝ) :
    (Z_alpha W₁ N₁ (1 / 2) + Z_alpha W₂ 1 (1 / 2)) - Z_alpha W₁ N₁ (1 / 2) = W₂ := by
  unfold Z_alpha
  simp

theorem zpool_single_event_shift_le {W₁ N₁ W₂ : ℝ} (hW₁ : 0 ≤ W₁) (hN₁ : 0 < N₁) :
    Z_pool W₁ N₁ W₂ 1 (1 / 2) - Z_alpha W₁ N₁ (1 / 2) ≤ W₂ / Real.sqrt (N₁ + 1) := by
  unfold Z_pool Z_alpha
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hs1 : Real.sqrt N₁ ≤ Real.sqrt (N₁ + 1) := Real.sqrt_le_sqrt (by linarith)
  have h1 : W₁ / Real.sqrt (N₁ + 1) ≤ W₁ / Real.sqrt N₁ := by
    rcases eq_or_lt_of_le hW₁ with rfl | hpos
    · simp
    · exact div_le_div_of_nonneg_left hW₁ (Real.sqrt_pos.mpr hN₁) hs1
  have hsplit : (W₁ + W₂) / Real.sqrt (N₁ + 1) =
      W₁ / Real.sqrt (N₁ + 1) + W₂ / Real.sqrt (N₁ + 1) := add_div _ _ _
  linarith

section NullCalibration

/-- Appendix B (`app:twoway`): pointwise and measure-level `χ²_2` over `χ²_1`
stochastic dominance `(Z₁²)/σ² ≤ (Z₁² + Z₂²)/σ²`. -/
theorem chi2_dominance_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z₁ Z₂ : Ω → ℝ) (σ t : ℝ) :
    μ {ω | t ≤ Z₁ ω ^ 2 / σ ^ 2} ≤ μ {ω | t ≤ (Z₁ ω ^ 2 + Z₂ ω ^ 2) / σ ^ 2} := by
  refine measure_mono fun ω hω => ?_
  dsimp only [Set.mem_setOf_eq] at hω ⊢
  have hadd : Z₁ ω ^ 2 / σ ^ 2 ≤ (Z₁ ω ^ 2 + Z₂ ω ^ 2) / σ ^ 2 :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg σ)
  exact hω.trans hadd

/-- Appendix B (`app:twoway`): for two independent non-degenerate centered Gaussians,
`(Z₁² + Z₂²)/σ²` strictly stochastically dominates `Z₁²/σ²` at every threshold `t > 0`. -/
theorem chi2_dominance_gaussian_strict (v : ℝ≥0) (hv : v ≠ 0) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    let μp : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 v)
    μp {p | t ≤ p.1 ^ 2 / σ ^ 2} < μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} := by
  intro μp
  let E₁ : Set (ℝ × ℝ) := {p | t ≤ p.1 ^ 2 / σ ^ 2}
  let E₂ : Set (ℝ × ℝ) := {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}
  let S : Set (ℝ × ℝ) := {p | p.1 ^ 2 / σ ^ 2 < t ∧ t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le measurable_const ((measurable_fst.pow_const 2).div_const _)
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_le measurable_const
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).div_const _)
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt ((measurable_fst.pow_const 2).div_const _) measurable_const).inter hE₂_meas
  have hdisj : Disjoint E₁ S := Set.disjoint_left.mpr fun p h1 h2 => not_lt_of_ge h1 h2.1
  have hunion : E₁ ∪ S = E₂ := by
    ext p
    simp only [Set.mem_union, Set.mem_setOf_eq, E₁, S, E₂]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg σ))
      · exact h
    · intro h
      by_cases h1 : t ≤ p.1 ^ 2 / σ ^ 2
      · exact Or.inl h1
      · exact Or.inr ⟨lt_of_not_ge h1, h⟩
  let a : ℝ := Real.sqrt t * σ
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr ht) hσ
  let A : Set ℝ := Ioo 0 (a / 2)
  let B : Set ℝ := Ioo a (a + 1)
  have hrect_sub : A ×ˢ B ⊆ S := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have hx_sq : x ^ 2 < (a / 2) ^ 2 := by
      have := sq_lt_sq' (by linarith [hx.1]) hx.2
      exact this
    have ha_sq : a ^ 2 = t * σ ^ 2 := by
      dsimp [a]; rw [mul_pow, Real.sq_sqrt ht.le]
    have hx_lt : x ^ 2 / σ ^ 2 < t := by
      rw [div_lt_iff₀ (sq_pos_of_pos hσ)]
      have h4 : (a / 2) ^ 2 < t * σ ^ 2 := by rw [div_pow, ha_sq]; linarith [mul_pos ht (sq_pos_of_pos hσ)]
      linarith
    have hy_sq : a ^ 2 < y ^ 2 := by
      have : a < y := hy.1
      nlinarith [ha, hy.1]
    have hxy_ge : t ≤ (x ^ 2 + y ^ 2) / σ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hσ)]
      nlinarith [sq_nonneg x, ha_sq, hy_sq]
    exact ⟨hx_lt, hxy_ge⟩
  have hvol_ac : volume ≪ gaussianReal 0 v := gaussianReal_absolutelyContinuous' 0 hv
  have hA_pos : 0 < gaussianReal 0 v A := by
    rw [pos_iff_ne_zero]
    intro h0
    have hv0 := hvol_ac h0
    have hvolA : ENNReal.ofReal (a / 2 - 0) = 0 := by
      rw [← Real.volume_Ioo (a := (0 : ℝ)) (b := a / 2)]
      exact hv0
    rw [sub_zero, ENNReal.ofReal_eq_zero] at hvolA
    linarith
  have hB_pos : 0 < gaussianReal 0 v B := by
    rw [pos_iff_ne_zero]
    intro h0
    have hv0 := hvol_ac h0
    have hvolB : volume B = ENNReal.ofReal ((a + 1) - a) := Real.volume_Ioo
    rw [hv0] at hvolB
    norm_num at hvolB
  have hrect_pos : 0 < μp (A ×ˢ B) := by
    dsimp [μp]
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
  have hS_pos : 0 < μp S := hrect_pos.trans_le (measure_mono hrect_sub)
  have h_add : μp E₂ = μp E₁ + μp S := by
    rw [← hunion, measure_union hdisj hS_meas]
  rw [h_add]
  exact ENNReal.lt_add_right (measure_ne_top μp E₁) hS_pos.ne'

end NullCalibration

/-! ### 15.7 Remark 5 General Partition Refinement, Appendix E Attainment & Quadrature Equivalence -/

/-- Remark 5 (`rem:partition`): for non-negative parts, ANY partition refinement
weakly raises the `ℓ_γ`-aggregated score `Z_{α,γ}` for every `α ∈ [0, 1)`. -/
theorem radon_refinement_le {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ)
    (ht : ∀ j ∈ s, (t j).Nonempty) (W' N' : ι → κ → ℝ)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1)
    (hW' : ∀ j ∈ s, ∀ l ∈ t j, 0 ≤ W' j l)
    (hN' : ∀ j ∈ s, ∀ l ∈ t j, 0 < N' j l) :
    let W : ι → ℝ := fun j => ∑ l ∈ t j, W' j l
    let N : ι → ℝ := fun j => ∑ l ∈ t j, N' j l
    (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) ^ (1 / gamma α) ≤
      (∑ j ∈ s, ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α) ^ (1 / gamma α) := by
  intro W N
  have hgpos : 0 < gamma α := gamma_pos h1
  have hpart : ∀ j ∈ s,
      (Z_alpha (W j) (N j) α) ^ gamma α ≤ ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α := by
    intro j hj
    have hrad := radon_inequality (t j) (ht j hj) (W' j) (N' j) h0 h1
      (fun l hl => hW' j hj l hl) (fun l hl => hN' j hj l hl)
    change Z_alpha (W j) (N j) α ≤
      (∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α) ^ (1 / gamma α) at hrad
    have hZnn : 0 ≤ Z_alpha (W j) (N j) α := by
      unfold Z_alpha
      have hWn : 0 ≤ W j := Finset.sum_nonneg fun l hl => hW' j hj l hl
      have hNp : 0 < N j := Finset.sum_pos (fun l hl => hN' j hj l hl) (ht j hj)
      exact div_nonneg hWn (Real.rpow_pos_of_pos hNp α).le
    have hrpow := Real.rpow_le_rpow hZnn hrad hgpos.le
    have hsum_nn : 0 ≤ ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α :=
      Finset.sum_nonneg fun l hl => Real.rpow_nonneg
        (div_nonneg (hW' j hj l hl) (Real.rpow_pos_of_pos (hN' j hj l hl) α).le) _
    rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hgpos.ne', Real.rpow_one] at hrpow
  have hsum_le : ∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α ≤
      ∑ j ∈ s, ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α :=
    Finset.sum_le_sum hpart
  have hcoarse_nn : 0 ≤ ∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hWn : 0 ≤ W j := Finset.sum_nonneg fun l hl => hW' j hj l hl
    have hNp : 0 < N j := Finset.sum_pos (fun l hl => hN' j hj l hl) (ht j hj)
    exact Real.rpow_nonneg (div_nonneg hWn (Real.rpow_pos_of_pos hNp α).le) _
  exact Real.rpow_le_rpow hcoarse_nn hsum_le (one_div_pos.mpr hgpos).le

/-- Remark 5 (`rem:partition`): for `α ∈ (0, 1)`, a partition refinement strictly raises
the score whenever any part has unequal sub-rates. -/
theorem radon_refinement_strict_lt {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ)
    (ht : ∀ j ∈ s, (t j).Nonempty) (W' N' : ι → κ → ℝ)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hW' : ∀ j ∈ s, ∀ l ∈ t j, 0 ≤ W' j l)
    (hN' : ∀ j ∈ s, ∀ l ∈ t j, 0 < N' j l)
    (hneq : ∃ j ∈ s, ∃ l₁ ∈ t j, ∃ l₂ ∈ t j, W' j l₁ / N' j l₁ ≠ W' j l₂ / N' j l₂) :
    let W : ι → ℝ := fun j => ∑ l ∈ t j, W' j l
    let N : ι → ℝ := fun j => ∑ l ∈ t j, N' j l
    (∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α) ^ (1 / gamma α) <
      (∑ j ∈ s, ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α) ^ (1 / gamma α) := by
  intro W N
  have hgpos : 0 < gamma α := gamma_pos h1
  have hpart_le : ∀ j ∈ s,
      (Z_alpha (W j) (N j) α) ^ gamma α ≤ ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α := by
    intro j hj
    have hrad := radon_inequality (t j) (ht j hj) (W' j) (N' j) h0.le h1
      (fun l hl => hW' j hj l hl) (fun l hl => hN' j hj l hl)
    change Z_alpha (W j) (N j) α ≤
      (∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α) ^ (1 / gamma α) at hrad
    have hZnn : 0 ≤ Z_alpha (W j) (N j) α := by
      unfold Z_alpha
      exact div_nonneg (Finset.sum_nonneg fun l hl => hW' j hj l hl)
        (Real.rpow_pos_of_pos (Finset.sum_pos (fun l hl => hN' j hj l hl) (ht j hj)) α).le
    have hrpow := Real.rpow_le_rpow hZnn hrad hgpos.le
    have hsum_nn : 0 ≤ ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α :=
      Finset.sum_nonneg fun l hl => Real.rpow_nonneg
        (div_nonneg (hW' j hj l hl) (Real.rpow_pos_of_pos (hN' j hj l hl) α).le) _
    rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hgpos.ne', Real.rpow_one] at hrpow
  obtain ⟨j0, hj0, l1, hl1, l2, hl2, hrate_ne⟩ := hneq
  have hj0_lt : (Z_alpha (W j0) (N j0) α) ^ gamma α <
      ∑ l ∈ t j0, (Z_alpha (W' j0 l) (N' j0 l) α) ^ gamma α := by
    have hle := hpart_le j0 hj0
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsum_nn : 0 ≤ ∑ l ∈ t j0, (Z_alpha (W' j0 l) (N' j0 l) α) ^ gamma α :=
      Finset.sum_nonneg fun l hl => Real.rpow_nonneg
        (div_nonneg (hW' j0 hj0 l hl) (Real.rpow_pos_of_pos (hN' j0 hj0 l hl) α).le) _
    have hrpow := congrArg (· ^ (1 / gamma α)) heq
    dsimp only at hrpow
    have hZnn : 0 ≤ Z_alpha (W j0) (N j0) α := by
      unfold Z_alpha
      exact div_nonneg (Finset.sum_nonneg fun l hl => hW' j0 hj0 l hl)
        (Real.rpow_pos_of_pos (Finset.sum_pos (fun l hl => hN' j0 hj0 l hl) (ht j0 hj0)) α).le
    rw [← Real.rpow_mul hZnn, mul_one_div_cancel hgpos.ne', Real.rpow_one] at hrpow
    have hiff := (radon_equality_iff (t j0) (ht j0 hj0) (W' j0) (N' j0) h0 h1
      (fun l hl => hW' j0 hj0 l hl) (fun l hl => hN' j0 hj0 l hl)).mp hrpow.symm
    exact hrate_ne (hiff l1 hl1 l2 hl2)
  have hsum_lt : ∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α <
      ∑ j ∈ s, ∑ l ∈ t j, (Z_alpha (W' j l) (N' j l) α) ^ gamma α :=
    Finset.sum_lt_sum hpart_le ⟨j0, hj0, hj0_lt⟩
  have hcoarse_nn : 0 ≤ ∑ j ∈ s, (Z_alpha (W j) (N j) α) ^ gamma α := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hWn : 0 ≤ W j := Finset.sum_nonneg fun l hl => hW' j hj l hl
    have hNp : 0 < N j := Finset.sum_pos (fun l hl => hN' j hj l hl) (ht j hj)
    exact Real.rpow_nonneg (div_nonneg hWn (Real.rpow_pos_of_pos hNp α).le) _
  exact Real.rpow_lt_rpow hcoarse_nn hsum_lt (one_div_pos.mpr hgpos)

/-- Appendix E (`app:radon`): the Radon lower bound `Z_α` on `(∑_s N_s^(1-γ) W_s^γ)^(1/γ)`
is explicitly attained by the constant-rate season profile `W_s = (W / N) * N_s`. -/
theorem radon_constant_rate_attained {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (N_s : ι → ℝ) (hN_s : ∀ j ∈ s, 0 < N_s j) {W α : ℝ} (hW : 0 ≤ W) (h0 : 0 ≤ α) (h1 : α < 1) :
    let N := ∑ j ∈ s, N_s j
    let W_s : ι → ℝ := fun j => (W / N) * N_s j
    ∑ j ∈ s, W_s j = W ∧
    (∑ j ∈ s, N_s j ^ (1 - gamma α) * W_s j ^ gamma α) ^ (1 / gamma α) = Z_alpha W N α := by
  intro N W_s
  have hN : 0 < N := Finset.sum_pos hN_s hs
  have hsum_W : ∑ j ∈ s, W_s j = W := by
    dsimp [W_s]
    rw [← Finset.mul_sum]
    change (W / N) * N = W
    exact div_mul_cancel₀ W hN.ne'
  refine ⟨hsum_W, ?_⟩
  have hterm : ∀ j ∈ s, N_s j ^ (1 - gamma α) * W_s j ^ gamma α =
      (Z_alpha (W_s j) (N_s j) α) ^ gamma α := by
    intro j hj
    unfold Z_alpha
    have hNj := hN_s j hj
    have hWj : 0 ≤ W_s j := mul_nonneg (div_nonneg hW hN.le) hNj.le
    rw [Real.div_rpow hWj (Real.rpow_pos_of_pos hNj α).le,
        ← Real.rpow_mul hNj.le, alpha_mul_gamma h1.ne,
        div_eq_mul_inv, ← Real.rpow_neg hNj.le, neg_sub]
    ring
  rw [Finset.sum_congr rfl hterm]
  rcases eq_or_lt_of_le h0 with rfl | h0pos
  · have hg : gamma 0 = 1 := by unfold gamma; norm_num
    simp only [hg, Real.rpow_one, Z_alpha, Real.rpow_zero, div_one]
    exact hsum_W
  · have hrate : ∀ j ∈ s, ∀ k ∈ s, W_s j / N_s j = W_s k / N_s k := by
      intro j hj k hk
      dsimp [W_s]
      rw [mul_div_cancel_right₀ _ (hN_s j hj).ne', mul_div_cancel_right₀ _ (hN_s k hk).ne']
    have heq := (radon_equality_iff s hs W_s N_s h0pos h1
      (fun j hj => mul_nonneg (div_nonneg hW hN.le) (hN_s j hj).le) hN_s).mpr hrate
    rw [hsum_W] at heq
    exact heq

/-- Appendix E (`app:radon`): relative to a reference season exposure `E₀`, a short
season `0 < N_i < E₀` receives strictly less weight under unnormalized `E₀^(1-γ) s_i^γ` than
under exposure-normalized `N_i^(1-γ) s_i^γ` when `α ∈ (0, 1)` (`γ > 1`) and `s_i > 0`. -/
theorem season_unnormalized_discounts_short_exposure {N_i E₀ s_i α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hNi : 0 < N_i) (hlt : N_i < E₀) (hs : 0 < s_i) :
    E₀ ^ (1 - gamma α) * s_i ^ gamma α < N_i ^ (1 - gamma α) * s_i ^ gamma α := by
  have hg1 : 1 < gamma α := one_lt_gamma h0 h1
  have hneg_exp : 1 - gamma α < 0 := by linarith
  have hE0 : 0 < E₀ := hNi.trans hlt
  have hpow_gt : N_i ^ (gamma α - 1) < E₀ ^ (gamma α - 1) :=
    Real.rpow_lt_rpow hNi.le hlt (sub_pos.mpr hg1)
  have hneg_pow : E₀ ^ (1 - gamma α) < N_i ^ (1 - gamma α) := by
    rw [show 1 - gamma α = -(gamma α - 1) by ring, Real.rpow_neg hE0.le, Real.rpow_neg hNi.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hNi _) hpow_gt
  exact mul_lt_mul_of_pos_right hneg_pow (Real.rpow_pos_of_pos hs _)

/-- Appendix E (`app:radon`): exact squared equivalence for quadrature `< Z_pool`,
and exact threshold `α < 1/2` when exposures and values match. -/
theorem quadrature_lt_zpool_iff_sq {W₁ N₁ W₂ N₂ α : ℝ}
    (hpool : 0 ≤ Z_pool W₁ N₁ W₂ N₂ α) :
    Real.sqrt (Z_alpha W₁ N₁ α ^ 2 + Z_alpha W₂ N₂ α ^ 2) < Z_pool W₁ N₁ W₂ N₂ α ↔
      Z_alpha W₁ N₁ α ^ 2 + Z_alpha W₂ N₂ α ^ 2 < Z_pool W₁ N₁ W₂ N₂ α ^ 2 := by
  conv_lhs => rw [← Real.sqrt_sq hpool]
  exact Real.sqrt_lt_sqrt_iff (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem quadrature_lt_zpool_equal_inputs_iff {W N α : ℝ} (hW : 0 < W) (hN : 0 < N) :
    Real.sqrt (Z_alpha W N α ^ 2 + Z_alpha W N α ^ 2) < Z_pool W N W N α ↔ α < 1 / 2 := by
  have hpool_pos : 0 < Z_pool W N W N α := by
    unfold Z_pool
    exact div_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) α)
  rw [quadrature_lt_zpool_iff_sq hpool_pos.le]
  unfold Z_alpha Z_pool
  have h2N : (N + N) ^ α = (2 : ℝ) ^ α * N ^ α := by
    rw [← two_mul, Real.mul_rpow (by norm_num) hN.le]
  rw [h2N]
  have hWpos : 0 < W ^ 2 := sq_pos_of_pos hW
  have hNα : 0 < N ^ α := Real.rpow_pos_of_pos hN α
  have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hlhs : (W / N ^ α) ^ 2 + (W / N ^ α) ^ 2 = 2 * W ^ 2 / (N ^ α) ^ 2 := by ring
  have hrhs : ((W + W) / ((2 : ℝ) ^ α * N ^ α)) ^ 2 =
      (4 / (2 : ℝ) ^ (2 * α)) * (W ^ 2 / (N ^ α) ^ 2) := by
    rw [show (2 : ℝ) ^ (2 * α) = ((2 : ℝ) ^ α) ^ 2 by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ α) 2, ← Real.rpow_mul (by norm_num)]; ring_nf]
    ring
  rw [hlhs, hrhs]
  have hbase_pos : 0 < W ^ 2 / (N ^ α) ^ 2 := div_pos hWpos (sq_pos_of_pos hNα)
  rw [show 2 * W ^ 2 / (N ^ α) ^ 2 = 2 * (W ^ 2 / (N ^ α) ^ 2) by ring,
      mul_lt_mul_iff_left₀ hbase_pos]
  have h2sq : (0 : ℝ) < (2 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos (by norm_num) _
  rw [lt_div_iff₀ h2sq]
  have h2_1 : (2 : ℝ) * (2 : ℝ) ^ (2 * α) = (2 : ℝ) ^ (1 + 2 * α) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h2_1, h4_eq, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h <;> linarith

/-! ### 15.8 Proposition 6 / Appendix C Null Extensions & KL for `Z_null` -/

/-- Section 1 (Eq. 2) & Appendix C (`app:null`): `Z_{0, r_avg} = W - r_avg N = WAA`. -/
theorem Z_null_zero_eq_waa (W N r_avg : ℝ) :
    Z_null W N r_avg 0 = W - r_avg * N := by
  simp [Z_null]

/-- Appendix C.1 (`sec:null`, Eq. 16): `Z_{α,λ} = (W - λ D) / N^α` equals `Z_null` at
`r₀ = λ D / N`. -/
theorem Z_null_lambda_eq {W N lam D α : ℝ} (hN : N ≠ 0) :
    (W - lam * D) / N ^ α = Z_null W N (lam * D / N) α := by
  unfold Z_null
  rw [div_mul_cancel₀ _ hN]

theorem prop_null_lambda_iff {W N lam D r_marg α : ℝ} (hN : 0 < N) :
    N ^ (-α) * ((r_marg - lam * D / N) - α * (W / N - lam * D / N)) > 0 ↔
      r_marg > (1 - α) * (lam * D / N) + α * (W / N) :=
  prop_null_iff hN

theorem prop_null_lambda_alpha_eff {W N lam D α : ℝ} (hW : W ≠ 0) (hN : N ≠ 0) :
    ((1 - α) * (lam * D / N) + α * (W / N)) / (W / N) = α + (1 - α) * (lam * D / W) := by
  have h1 := prop_null_alpha_eff (r₀ := lam * D / N) (α := α) (div_ne_zero hW hN)
  have hratio : (lam * D / N) / (W / N) = lam * D / W := by field_simp [hN, hW]
  rwa [hratio] at h1

/-- Appendix C (`app:null`): raising the null rate `r₀` strictly increases the effective
exponent `α_eff = α + (1 - α) r₀ / r̄` whenever `α < 1` and `r̄ > 0`. -/
theorem prop_null_alpha_eff_strictMono_r0 {r_bar α : ℝ} (hα : α < 1) (hr : 0 < r_bar) :
    StrictMono (fun r₀ : ℝ => α + (1 - α) * (r₀ / r_bar)) := by
  intro a b hab
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hdiv : a / r_bar < b / r_bar := div_lt_div_of_pos_right hab hr
  linarith [mul_lt_mul_of_pos_left hdiv h1α]

/-- Appendix C (`app:null`): when `W - r₀ N > 0` and `N > 1`, `Z_{α,r₀}` is strictly
decreasing in `α` (the positive-numerator counterpart to `prop_null_neg_numerator_strictMono_alpha`). -/
theorem prop_null_pos_numerator_strictAnti_alpha {W N r₀ α₁ α₂ : ℝ}
    (hpos : 0 < W - r₀ * N) (hN : 1 < N) (hα : α₁ < α₂) :
    Z_null W N r₀ α₂ < Z_null W N r₀ α₁ := by
  unfold Z_null
  have hpow : N ^ α₁ < N ^ α₂ := Real.rpow_lt_rpow_of_exponent_lt hN hα
  have hNpos : 0 < N := by linarith
  have hp1 : 0 < N ^ α₁ := Real.rpow_pos_of_pos hNpos α₁
  exact div_lt_div_of_pos_left hpos hp1 hpow

/-- Remark 6 & Appendix C (`rem:interp`, `prop:null`): KL divergence against a general null
rate `r₀`, `D_KL(N(W/N, σ²/N) ‖ N(r₀, σ²/N)) = (W - r₀ N)² / (2σ² N)`, and
`Z_{1/2, r₀} = sgn(W - r₀ N) σ √(2 D_KL)`. -/
theorem kl_gaussian_zwar_null {W N r₀ σ : ℝ} (hN : 0 < N) (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2 / N, by positivity⟩
    InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal r₀ v) =
      ENNReal.ofReal ((W - r₀ * N) ^ 2 / (2 * σ ^ 2 * N)) ∧
    Real.sign (W - r₀ * N) * σ * Real.sqrt
        (2 * (InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal r₀ v)).toReal) =
      Z_null W N r₀ (1 / 2) := by
  intro v
  have hv_pos : (0 : ℝ) < (v : ℝ) := by dsimp [v]; positivity
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hkl : InformationTheory.klDiv (gaussianReal (W / N) v) (gaussianReal r₀ v) =
      ENNReal.ofReal ((W - r₀ * N) ^ 2 / (2 * σ ^ 2 * N)) := by
    rw [klDiv_gaussianReal_same_var (W / N) r₀ v hv_ne]
    congr 1
    dsimp [v]
    field_simp [hN.ne', hσ.ne']
  refine ⟨hkl, ?_⟩
  rw [hkl, ENNReal.toReal_ofReal (by positivity)]
  have h2D : 2 * ((W - r₀ * N) ^ 2 / (2 * σ ^ 2 * N)) = (W - r₀ * N) ^ 2 / (σ ^ 2 * N) := by
    field_simp [hσ.ne', hN.ne']
  rw [h2D, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg σ),
      Real.sqrt_sq hσ.le, Real.sqrt_eq_rpow]
  have h1 : σ * (|W - r₀ * N| / (σ * N ^ (1 / 2 : ℝ))) = |W - r₀ * N| / N ^ (1 / 2 : ℝ) := by
    field_simp [hσ.ne']
  calc Real.sign (W - r₀ * N) * σ * (|W - r₀ * N| / (σ * N ^ (1 / 2 : ℝ)))
      = Real.sign (W - r₀ * N) * (σ * (|W - r₀ * N| / (σ * N ^ (1 / 2 : ℝ)))) := by ring
    _ = Real.sign (W - r₀ * N) * (|W - r₀ * N| / N ^ (1 / 2 : ℝ)) := by rw [h1]
    _ = (Real.sign (W - r₀ * N) * |W - r₀ * N|) / N ^ (1 / 2 : ℝ) := by ring
    _ = (W - r₀ * N) / N ^ (1 / 2 : ℝ) := by rw [real_sign_mul_abs]
    _ = Z_null W N r₀ (1 / 2) := rfl

/-! ### 15.9 Appendix H Direct Delta Method on `Z_twoway` & Pairwise Rounding Bound -/

/-- Appendix B & H (`app:twoway`, `app:uncert`): when both coordinates are non-negative,
`Z_{1/2, 2D} = √(Z₁² + Z₂²)`. -/
theorem Z_twoway_half_both_nonneg {W₁ N₁ W₂ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h1 : 0 ≤ W₁) (h2 : 0 ≤ W₂) :
    Z_twoway W₁ N₁ W₂ N₂ (1 / 2) =
      Real.sqrt (Z_alpha W₁ N₁ (1 / 2) ^ 2 + Z_alpha W₂ N₂ (1 / 2) ^ 2) := by
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hZ1_nn : 0 ≤ Z_alpha W₁ N₁ (1 / 2) := by
    unfold Z_alpha; exact div_nonneg h1 (Real.rpow_pos_of_pos hN₁ _).le
  have hZ2_nn : 0 ≤ Z_alpha W₂ N₂ (1 / 2) := by
    unfold Z_alpha; exact div_nonneg h2 (Real.rpow_pos_of_pos hN₂ _).le
  have hI : I_twoway W₁ N₁ W₂ N₂ (1 / 2) =
      Z_alpha W₁ N₁ (1 / 2) ^ 2 + Z_alpha W₂ N₂ (1 / 2) ^ 2 := by
    unfold I_twoway
    rw [twoway_I_alt_form hN₁ (by norm_num), twoway_I_alt_form hN₂ (by norm_num), hg,
        signedPow_nonneg hZ1_nn (by norm_num), signedPow_nonneg hZ2_nn (by norm_num),
        Real.rpow_two, Real.rpow_two]
  have hInn : 0 ≤ I_twoway W₁ N₁ W₂ N₂ (1 / 2) := by rw [hI]; positivity
  unfold Z_twoway
  rw [hg, signedPow_nonneg hInn (by norm_num), ← Real.sqrt_eq_rpow, hI]

private lemma same_sign_or_zero_I_half_ne_zero {μ₁ μ₂ PA BF : ℝ}
    (hPA : 0 < PA) (hBF : 0 < BF) (hne : μ₁ ≠ 0 ∨ μ₂ ≠ 0)
    (hsame : (0 ≤ μ₁ ∧ 0 ≤ μ₂) ∨ (μ₁ ≤ 0 ∧ μ₂ ≤ 0)) :
    I_twoway μ₁ PA μ₂ BF (1 / 2) ≠ 0 ∧
      |Z_twoway μ₁ PA μ₂ BF (1 / 2)| = Real.sqrt (μ₁ ^ 2 / PA + μ₂ ^ 2 / BF) := by
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hss_pos : 0 < μ₁ ^ 2 / PA + μ₂ ^ 2 / BF := by
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero h1) hPA)
        (div_nonneg (sq_nonneg _) hBF.le)
    · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hPA.le)
        (div_pos (sq_pos_of_ne_zero h2) hBF)
  have hI_abs : |I_twoway μ₁ PA μ₂ BF (1 / 2)| = μ₁ ^ 2 / PA + μ₂ ^ 2 / BF := by
    unfold I_twoway
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [signedPow_nonneg h1 (by norm_num), signedPow_nonneg h2 (by norm_num),
          Real.rpow_two, Real.rpow_two, abs_of_nonneg (by positivity)]
    · have hs1 : signedPow μ₁ 2 = -(μ₁ ^ 2) := by
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · simp [signedPow_zero_left]
        · rw [signedPow_neg hlt, Real.rpow_two]; ring
      have hs2 : signedPow μ₂ 2 = -(μ₂ ^ 2) := by
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · simp [signedPow_zero_left]
        · rw [signedPow_neg hlt, Real.rpow_two]; ring
      rw [hs1, hs2, show -(μ₁ ^ 2) / PA + -(μ₂ ^ 2) / BF = -(μ₁ ^ 2 / PA + μ₂ ^ 2 / BF) by ring,
          abs_neg, abs_of_pos hss_pos]
  have hIne : I_twoway μ₁ PA μ₂ BF (1 / 2) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hI_abs; linarith
  have hZabs : |Z_twoway μ₁ PA μ₂ BF (1 / 2)| = Real.sqrt (μ₁ ^ 2 / PA + μ₂ ^ 2 / BF) := by
    unfold Z_twoway signedPow
    rw [hg, show (1 : ℝ) / 2 = 1 / 2 by norm_num, abs_mul]
    have hs : |Real.sign (I_twoway μ₁ PA μ₂ BF (1 / 2))| = 1 := by
      rcases lt_or_gt_of_ne hIne with hn | hp
      · rw [Real.sign_of_neg hn]; norm_num
      · rw [Real.sign_of_pos hp]; norm_num
    rw [hs, one_mul, hI_abs, abs_of_nonneg (Real.rpow_nonneg hss_pos.le _), Real.sqrt_eq_rpow]
  exact ⟨hIne, hZabs⟩

/-- Appendix H (`app:uncert`): direct Fréchet derivative of `Z_{1/2, 2D}` in `(W₁, W₂)`
on same-sign coordinates or when one coordinate vanishes (away from `(0, 0)`), and unit-norm
gradient in standardized `(Z₁, Z₂)` coordinates (`‖∇‖² = 1`). -/
theorem delta_method_Z_twoway_half_grad_norm_sq {z₁ z₂ PA BF : ℝ}
    (hPA : 0 < PA) (hBF : 0 < BF) (hne : z₁ ≠ 0 ∨ z₂ ≠ 0)
    (hsame : (0 ≤ z₁ ∧ 0 ≤ z₂) ∨ (z₁ ≤ 0 ∧ z₂ ≤ 0)) :
    let D := Real.sqrt (z₁ ^ 2 + z₂ ^ 2)
    let g₁ := |z₁| / D
    let g₂ := |z₂| / D
    HasFDerivAt (fun p : ℝ × ℝ => Z_twoway (p.1 * Real.sqrt PA) PA (p.2 * Real.sqrt BF) BF (1 / 2))
      (g₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (z₁, z₂) ∧
    g₁ ^ 2 + g₂ ^ 2 = 1 := by
  intro D g₁ g₂
  let μ₁ := z₁ * Real.sqrt PA
  let μ₂ := z₂ * Real.sqrt BF
  have hsPA : 0 < Real.sqrt PA := Real.sqrt_pos.mpr hPA
  have hsBF : 0 < Real.sqrt BF := Real.sqrt_pos.mpr hBF
  have hneμ : μ₁ ≠ 0 ∨ μ₂ ≠ 0 := by
    rcases hne with h1 | h2
    · exact Or.inl (mul_ne_zero h1 hsPA.ne')
    · exact Or.inr (mul_ne_zero h2 hsBF.ne')
  have hsameμ : (0 ≤ μ₁ ∧ 0 ≤ μ₂) ∨ (μ₁ ≤ 0 ∧ μ₂ ≤ 0) := by
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨mul_nonneg h1 hsPA.le, mul_nonneg h2 hsBF.le⟩
    · exact Or.inr ⟨mul_nonpos_of_nonpos_of_nonneg h1 hsPA.le, mul_nonpos_of_nonpos_of_nonneg h2 hsBF.le⟩
  obtain ⟨hI, hZabs⟩ := same_sign_or_zero_I_half_ne_zero hPA hBF hneμ hsameμ
  have hfd := Z_twoway_hasFDerivAt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hPA hBF hI
  have hlin : HasFDerivAt (fun p : ℝ × ℝ => (p.1 * Real.sqrt PA, p.2 * Real.sqrt BF))
      ((Real.sqrt PA • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Real.sqrt BF • ContinuousLinearMap.snd ℝ ℝ ℝ)) (z₁, z₂) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 * Real.sqrt PA)
        (Real.sqrt PA • ContinuousLinearMap.fst ℝ ℝ ℝ) (z₁, z₂) := by
      simpa [mul_comm] using
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z₁, z₂))).const_mul (Real.sqrt PA))
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 * Real.sqrt BF)
        (Real.sqrt BF • ContinuousLinearMap.snd ℝ ℝ ℝ) (z₁, z₂) := by
      simpa [mul_comm] using
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z₁, z₂))).const_mul (Real.sqrt BF))
    exact h1.prodMk h2
  have hcomp := hfd.comp (z₁, z₂) hlin
  have hss_pos : 0 < z₁ ^ 2 + z₂ ^ 2 := by
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  have hD_eq : Real.sqrt (μ₁ ^ 2 / PA + μ₂ ^ 2 / BF) = D := by
    have hμsq : μ₁ ^ 2 / PA + μ₂ ^ 2 / BF = z₁ ^ 2 + z₂ ^ 2 := by
      dsimp [μ₁, μ₂]
      rw [mul_pow, mul_pow, Real.sq_sqrt hPA.le, Real.sq_sqrt hBF.le]
      field_simp [hPA.ne', hBF.ne']
    rw [hμsq]
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hnorm_sq : g₁ ^ 2 + g₂ ^ 2 = 1 := by
    dsimp [g₁, g₂, D]
    rw [div_pow, div_pow, Real.sq_sqrt hss_pos.le, sq_abs, sq_abs, ← add_div, div_self hss_pos.ne']
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hss_pos
  have hZabs_D : |Z_twoway μ₁ PA μ₂ BF (1 / 2)| = D := hZabs.trans hD_eq
  have h_fst : Real.sqrt PA * ((|μ₁| / PA) ^ (gamma (1 / 2) - 1) *
      |Z_twoway μ₁ PA μ₂ BF (1 / 2)| ^ (1 - gamma (1 / 2))) = g₁ := by
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_one, Real.rpow_neg_one, hZabs_D]
    dsimp [μ₁, g₁]
    rw [abs_mul, abs_of_pos hsPA]
    have hsqPA : Real.sqrt PA ^ 2 = PA := Real.sq_sqrt hPA.le
    calc Real.sqrt PA * ((|z₁| * Real.sqrt PA / PA) * D⁻¹)
        = (Real.sqrt PA ^ 2 / PA) * (|z₁| / D) := by rw [div_eq_mul_inv]; ring
      _ = (PA / PA) * (|z₁| / D) := by rw [hsqPA]
      _ = |z₁| / D := by rw [div_self hPA.ne', one_mul]
  have h_snd : Real.sqrt BF * ((|μ₂| / BF) ^ (gamma (1 / 2) - 1) *
      |Z_twoway μ₁ PA μ₂ BF (1 / 2)| ^ (1 - gamma (1 / 2))) = g₂ := by
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_one, Real.rpow_neg_one, hZabs_D]
    dsimp [μ₂, g₂]
    rw [abs_mul, abs_of_pos hsBF]
    have hsqBF : Real.sqrt BF ^ 2 = BF := Real.sq_sqrt hBF.le
    calc Real.sqrt BF * ((|z₂| * Real.sqrt BF / BF) * D⁻¹)
        = (Real.sqrt BF ^ 2 / BF) * (|z₂| / D) := by rw [div_eq_mul_inv]; ring
      _ = (BF / BF) * (|z₂| / D) := by rw [hsqBF]
      _ = |z₂| / D := by rw [div_self hBF.ne', one_mul]
  refine ⟨?_, hnorm_sq⟩
  convert hcomp using 1
  refine ContinuousLinearMap.ext fun p => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, smul_eq_mul]
  calc g₁ * p.1 + g₂ * p.2
      = (Real.sqrt PA * ((|μ₁| / PA) ^ (gamma (1 / 2) - 1) *
          |Z_twoway μ₁ PA μ₂ BF (1 / 2)| ^ (1 - gamma (1 / 2)))) * p.1 +
        (Real.sqrt BF * ((|μ₂| / BF) ^ (gamma (1 / 2) - 1) *
          |Z_twoway μ₁ PA μ₂ BF (1 / 2)| ^ (1 - gamma (1 / 2)))) * p.2 := by rw [h_fst, h_snd]
    _ = (|μ₁| / PA) ^ (gamma (1 / 2) - 1) * |Z_twoway μ₁ PA μ₂ BF (1 / 2)| ^ (1 - gamma (1 / 2)) *
          (Real.sqrt PA * p.1) +
        (|μ₂| / BF) ^ (gamma (1 / 2) - 1) * |Z_twoway μ₁ PA μ₂ BF (1 / 2)| ^ (1 - gamma (1 / 2)) *
          (Real.sqrt BF * p.2) := by ring

section DeltaMethodVar

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Appendix H (`app:uncert`): under the model of Proposition 3 (`Var(W_k) = N_k σ²`,
uncorrelated roles), the first-order delta-method linearization of `Z_{1/2, 2D}` at `(μ₁, μ₂)`
has exact variance `σ²` whenever `μ₁, μ₂` have the same sign or one vanishes (away from `(0, 0)`). -/
theorem delta_method_Z_twoway_half_linear_var (W₁ W₂ : Ω → ℝ) {PA BF μ₁ μ₂ σ : ℝ}
    (h1 : MemLp W₁ 2 μ) (h2 : MemLp W₂ 2 μ)
    (huncorr : cov[W₁, W₂; μ] = 0)
    (hv1 : variance W₁ μ = PA * σ ^ 2) (hv2 : variance W₂ μ = BF * σ ^ 2)
    (hPA : 0 < PA) (hBF : 0 < BF) (hne : μ₁ ≠ 0 ∨ μ₂ ≠ 0)
    (hsame : (0 ≤ μ₁ ∧ 0 ≤ μ₂) ∨ (μ₁ ≤ 0 ∧ μ₂ ≤ 0)) :
    variance (fun ω =>
      fderiv ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF (1 / 2)) (μ₁, μ₂)
        (W₁ ω - μ₁, W₂ ω - μ₂)) μ = σ ^ 2 := by
  obtain ⟨hI, hZabs⟩ := same_sign_or_zero_I_half_ne_zero hPA hBF hne hsame
  have hfd := Z_twoway_hasFDerivAt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hPA hBF hI
  rw [hfd.fderiv]
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  let D : ℝ := |Z_twoway μ₁ PA μ₂ BF (1 / 2)|
  have hD_eq : D = Real.sqrt (μ₁ ^ 2 / PA + μ₂ ^ 2 / BF) := hZabs
  have hD_pos : 0 < D := by
    rw [hD_eq]
    rcases hne with hμ1 | hμ2
    · exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hμ1) hPA)
        (div_nonneg (sq_nonneg _) hBF.le))
    · exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hPA.le)
        (div_pos (sq_pos_of_ne_zero hμ2) hBF))
  let c₁ : ℝ := (|μ₁| / PA) ^ (gamma (1 / 2) - 1) * D ^ (1 - gamma (1 / 2))
  let c₂ : ℝ := (|μ₂| / BF) ^ (gamma (1 / 2) - 1) * D ^ (1 - gamma (1 / 2))
  have heval : (fun ω =>
      (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (W₁ ω - μ₁, W₂ ω - μ₂)) =
      fun ω => (c₁ * W₁ ω + c₂ * W₂ ω) - (c₁ * μ₁ + c₂ * μ₂) := by
    ext ω
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  change variance (fun ω =>
      (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (W₁ ω - μ₁, W₂ ω - μ₂)) μ = σ ^ 2
  rw [heval]
  have hL2_1 : MemLp (fun ω => c₁ * W₁ ω) 2 μ := h1.const_mul c₁
  have hL2_2 : MemLp (fun ω => c₂ * W₂ ω) 2 μ := h2.const_mul c₂
  have hL2_sum : MemLp (fun ω => c₁ * W₁ ω + c₂ * W₂ ω) 2 μ := hL2_1.add hL2_2
  rw [variance_sub_const hL2_sum.aestronglyMeasurable, variance_fun_add hL2_1 hL2_2]
  have hcov : cov[fun ω => c₁ * W₁ ω, fun ω => c₂ * W₂ ω; μ] = 0 := by
    rw [covariance_const_mul_left, covariance_const_mul_right, huncorr, mul_zero, mul_zero]
  rw [hcov, variance_const_mul, variance_const_mul, hv1, hv2]
  have hc1_eq : c₁ = (|μ₁| / PA) / D := by
    dsimp [c₁]
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hc2_eq : c₂ = (|μ₂| / BF) / D := by
    dsimp [c₂]
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hD_sq : D ^ 2 = μ₁ ^ 2 / PA + μ₂ ^ 2 / BF := by
    rw [hD_eq, Real.sq_sqrt (by positivity)]
  have hcoeff : c₁ ^ 2 * PA + c₂ ^ 2 * BF = 1 := by
    rw [hc1_eq, hc2_eq, div_pow, div_pow, div_pow, div_pow, sq_abs μ₁, sq_abs μ₂]
    have hPAne : PA ≠ 0 := hPA.ne'
    have hBFne : BF ≠ 0 := hBF.ne'
    have hDne : D ^ 2 ≠ 0 := (sq_pos_of_pos hD_pos).ne'
    have hsum_eq : (μ₁ ^ 2 / PA ^ 2) / D ^ 2 * PA + (μ₂ ^ 2 / BF ^ 2) / D ^ 2 * BF =
        (μ₁ ^ 2 / PA + μ₂ ^ 2 / BF) / D ^ 2 := by
      field_simp [hPAne, hBFne, hDne]
    rw [hsum_eq, hD_sq, div_self (by rw [← hD_sq]; exact hDne)]
  calc c₁ ^ 2 * (PA * σ ^ 2) + 2 * 0 + c₂ ^ 2 * (BF * σ ^ 2)
      = (c₁ ^ 2 * PA + c₂ ^ 2 * BF) * σ ^ 2 := by ring
    _ = 1 * σ ^ 2 := by rw [hcoeff]
    _ = σ ^ 2 := one_mul _

end DeltaMethodVar

/-- Appendix H (`app:uncert`): in the opposite-sign regime, as one coordinate dominates
(`z₂ / z₁ → 0`), the delta-method variance multiplier `(z₁² + z₂²) / |z₁² - z₂²|` converges to `1`. -/
theorem delta_method_opp_sign_ratio_tendsto_one {z₁ : ℝ} (hz₁ : z₁ ≠ 0) :
    Tendsto (fun r : ℝ => (z₁ ^ 2 + (r * z₁) ^ 2) / |z₁ ^ 2 - (r * z₁) ^ 2|) (𝓝 0) (𝓝 1) := by
  have heq : (fun r : ℝ => (z₁ ^ 2 + (r * z₁) ^ 2) / |z₁ ^ 2 - (r * z₁) ^ 2|) =
      fun r : ℝ => (1 + r ^ 2) / |1 - r ^ 2| := by
    ext r
    have h1 : z₁ ^ 2 + (r * z₁) ^ 2 = z₁ ^ 2 * (1 + r ^ 2) := by ring
    have h2 : |z₁ ^ 2 - (r * z₁) ^ 2| = z₁ ^ 2 * |1 - r ^ 2| := by
      rw [show z₁ ^ 2 - (r * z₁) ^ 2 = z₁ ^ 2 * (1 - r ^ 2) by ring, abs_mul,
          abs_of_pos (sq_pos_of_ne_zero hz₁)]
    rw [h1, h2]
    field_simp [sq_pos_of_ne_zero hz₁]
  rw [heq]
  have hcont : ContinuousAt (fun r : ℝ => (1 + r ^ 2) / |1 - r ^ 2|) 0 := by
    refine (continuousAt_const.add (continuousAt_id.pow 2)).div
      ((continuousAt_const.sub (continuousAt_id.pow 2)).abs) ?_
    norm_num
  simpa using hcont.tendsto

/-- Appendix H (`app:uncert`): rounding `WAR` by `|δ₁|, |δ₂| ≤ ε` perturbs the difference
between two players' `Z_α` scores by at most `ε / N₁^α + ε / N₂^α`. -/
theorem app_h_rounding_pair_diff_bound {W₁ δ₁ N₁ W₂ δ₂ N₂ α ε : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hδ₁ : |δ₁| ≤ ε) (hδ₂ : |δ₂| ≤ ε) :
    |(Z_alpha (W₁ + δ₁) N₁ α - Z_alpha (W₂ + δ₂) N₂ α) -
        (Z_alpha W₁ N₁ α - Z_alpha W₂ N₂ α)| ≤
      ε / N₁ ^ α + ε / N₂ ^ α := by
  have h1 := (app_h_rounding_shift (W := W₁) (ΔW := δ₁) (N := N₁) (α := α) hN₁).2
  have h2 := (app_h_rounding_shift (W := W₂) (ΔW := δ₂) (N := N₂) (α := α) hN₂).2
  have hid : (Z_alpha (W₁ + δ₁) N₁ α - Z_alpha (W₂ + δ₂) N₂ α) -
        (Z_alpha W₁ N₁ α - Z_alpha W₂ N₂ α) =
      (Z_alpha (W₁ + δ₁) N₁ α - Z_alpha W₁ N₁ α) -
        (Z_alpha (W₂ + δ₂) N₂ α - Z_alpha W₂ N₂ α) := by ring
  rw [hid]
  calc |(Z_alpha (W₁ + δ₁) N₁ α - Z_alpha W₁ N₁ α) -
          (Z_alpha (W₂ + δ₂) N₂ α - Z_alpha W₂ N₂ α)|
      ≤ |Z_alpha (W₁ + δ₁) N₁ α - Z_alpha W₁ N₁ α| +
          |Z_alpha (W₂ + δ₂) N₂ α - Z_alpha W₂ N₂ α| := abs_sub _ _
    _ = |δ₁| / N₁ ^ α + |δ₂| / N₂ ^ α := by rw [h1, h2]
    _ ≤ ε / N₁ ^ α + ε / N₂ ^ α := by
        gcongr

/-! ### 15.10 Continuity in α, α → 1⁻ Limit, Noise/Calibration Corollaries, & Opposite-Sign Delta Method -/

/-- Sec. 1 & 3 (`eq:family`): for fixed `W` and `N > 0`, `α ↦ Z_α(W, N, α)` is continuous on `ℝ`. -/
theorem z_alpha_continuous_alpha {W N : ℝ} (hN : 0 < N) :
    Continuous (fun α : ℝ => Z_alpha W N α) := by
  unfold Z_alpha
  exact continuous_const.div
    (continuous_const.rpow continuous_id fun _ => Or.inl hN.ne')
    fun α => (Real.rpow_pos_of_pos hN α).ne'

/-- Sec. 1 & 3 (`eq:family`): with the exposure floor `max N 1`, `α ↦ Z_α(W, max N 1, α)`
is continuous on `ℝ` for every `W, N : ℝ`. -/
theorem z_alpha_floored_continuous_alpha (W N : ℝ) :
    Continuous (fun α : ℝ => Z_alpha_floored W N α) :=
  z_alpha_continuous_alpha (lt_of_lt_of_le zero_lt_one (le_max_right N 1))

private lemma signedPow_continuousAt_comp {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hga : 0 < g a) :
    ContinuousAt (fun t => signedPow (f t) (g t)) a := by
  rcases lt_trichotomy (f a) 0 with hfa | hfa0 | hfa
  · have hev : (fun t => signedPow (f t) (g t)) =ᶠ[𝓝 a] fun t => -((-f t) ^ (g t)) := by
      filter_upwards [hf.eventually (Iio_mem_nhds hfa)] with t ht
      exact signedPow_neg ht
    have hcont : ContinuousAt (fun t => -((-f t) ^ (g t))) a :=
      (hf.neg.rpow hg (Or.inl (neg_pos.mpr hfa).ne')).neg
    exact hcont.congr_of_eventuallyEq hev
  · rw [ContinuousAt, hfa0, signedPow_zero_left hga]
    set p₀ := g a / 2
    have hp₀ : 0 < p₀ := half_pos hga
    have hge : ∀ᶠ t in 𝓝 a, p₀ ≤ g t := hg.eventually (Ici_mem_nhds (half_lt_self hga))
    have hle1 : ∀ᶠ t in 𝓝 a, |f t| ≤ 1 := by
      have h0 : |f a| < 1 := by simp [hfa0]
      filter_upwards [(continuous_abs.continuousAt.comp hf).eventually (Iio_mem_nhds h0)] with t ht
      exact ht.le
    have hbound : ∀ᶠ t in 𝓝 a, ‖signedPow (f t) (g t)‖ ≤ |f t| ^ p₀ := by
      filter_upwards [hge, hle1] with t hgt hft1
      have hgt_pos : 0 < g t := lt_of_lt_of_le hp₀ hgt
      unfold signedPow
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hs : |Real.sign (f t)| ≤ 1 := by
        rcases lt_trichotomy (f t) 0 with ht | h0 | ht
        · simp [Real.sign_of_neg ht]
        · simp [h0, Real.sign_zero]
        · simp [Real.sign_of_pos ht]
      calc |Real.sign (f t)| * |f t| ^ g t
          ≤ 1 * |f t| ^ g t := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (abs_nonneg _) _)
        _ = |f t| ^ g t := one_mul _
        _ ≤ |f t| ^ p₀ := by
            rcases eq_or_ne (f t) 0 with h0 | hne
            · simp [h0, Real.zero_rpow hgt_pos.ne', Real.zero_rpow hp₀.ne']
            · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hne) hft1 hgt
    have htend : Tendsto (fun t => |f t| ^ p₀) (𝓝 a) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ => |u| ^ p₀) :=
        continuous_abs.rpow_const fun _ => Or.inr hp₀.le
      have hcomp := (hc.continuousAt (x := f a)).comp hf
      simpa [hfa0, Real.zero_rpow hp₀.ne'] using hcomp.tendsto
    exact squeeze_zero_norm' hbound htend
  · have hev : (fun t => signedPow (f t) (g t)) =ᶠ[𝓝 a] fun t => (f t) ^ (g t) := by
      filter_upwards [hf.eventually (Ioi_mem_nhds hfa), hg.eventually (Ioi_mem_nhds hga)] with t ht hgt
      exact signedPow_nonneg ht.le hgt
    exact (hf.rpow hg (Or.inl hfa.ne')).congr_of_eventuallyEq hev

/-- Sec. 3.5 (`def:twoway`): for `PA, BF > 0` and any `W₁, W₂ : ℝ`, `α ↦ Z_{α,2D}(W₁, PA, W₂, BF)`
is continuous on `(-∞, 1)` (in particular on `[0, 1)`, connecting continuously to `W₁ + W₂` at `α = 0`). -/
theorem Z_twoway_continuous_alpha {W₁ PA W₂ BF : ℝ} (hPA : 0 < PA) (hBF : 0 < BF) :
    ContinuousOn (fun α : ℝ => Z_twoway W₁ PA W₂ BF α) (Iio 1) := by
  intro α hα
  have h1α : (1 : ℝ) - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  have hγ_cont : ContinuousAt gamma α :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1α
  have hγ_pos : 0 < gamma α := gamma_pos hα
  have hPA_cont : ContinuousAt (fun t => PA ^ (gamma t - 1)) α :=
    continuousAt_const.rpow (hγ_cont.sub continuousAt_const) (Or.inl hPA.ne')
  have hBF_cont : ContinuousAt (fun t => BF ^ (gamma t - 1)) α :=
    continuousAt_const.rpow (hγ_cont.sub continuousAt_const) (Or.inl hBF.ne')
  have hI_cont : ContinuousAt (fun t => I_twoway W₁ PA W₂ BF t) α := by
    unfold I_twoway
    have h1 := (signedPow_continuousAt_comp (continuousAt_const (y := W₁)) hγ_cont hγ_pos).div
      hPA_cont (Real.rpow_pos_of_pos hPA _).ne'
    have h2 := (signedPow_continuousAt_comp (continuousAt_const (y := W₂)) hγ_cont hγ_pos).div
      hBF_cont (Real.rpow_pos_of_pos hBF _).ne'
    exact h1.add h2
  have hinv_cont : ContinuousAt (fun t => 1 / gamma t) α := by
    simpa only [one_div_gamma] using continuousAt_const.sub continuousAt_id
  have hinv_pos : 0 < 1 / gamma α := one_div_pos.mpr hγ_pos
  exact (signedPow_continuousAt_comp hI_cont hinv_cont hinv_pos).continuousWithinAt

private lemma I_twoway_rate_form {W₁ N₁ W₂ N₂ α : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    I_twoway W₁ N₁ W₂ N₂ α =
      N₁ * signedPow (W₁ / N₁) (gamma α) + N₂ * signedPow (W₂ / N₂) (gamma α) := by
  have hterm : ∀ W N : ℝ, 0 < N →
      signedPow W (gamma α) / N ^ (gamma α - 1) = N * signedPow (W / N) (gamma α) := by
    intro W N hN
    have hW : W = N * (W / N) := by field_simp [hN.ne']
    conv_lhs => rw [hW, signedPow_mul_pos hN]
    rw [Real.rpow_sub hN, Real.rpow_one]
    have hNp : N ^ gamma α ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    field_simp [hN.ne', hNp]
  unfold I_twoway
  rw [hterm W₁ N₁ hN₁, hterm W₂ N₂ hN₂]

private lemma tendsto_gamma_atTop : Tendsto gamma (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun α : ℝ => (1 : ℝ) - α) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun α : ℝ => (1 : ℝ) - α) 1 := continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun α (hα : α < 1) => sub_pos.mpr hα
  have hinv := tendsto_inv_nhdsGT_zero.comp hsub
  refine hinv.congr' ?_
  filter_upwards with α
  simp [gamma, one_div]

private lemma tendsto_rpow_one_sub {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ => c ^ (1 - α)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (fun α : ℝ => c ^ (1 - α)) 1 :=
    continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl hc.ne')
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma Z_twoway_tendsto_one_left_of_abs_gt {W₁ N₁ W₂ N₂ : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hgt : |W₂ / N₂| < |W₁ / N₁|) :
    Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 (W₁ / N₁)) := by
  set r₁ := W₁ / N₁
  set r₂ := W₂ / N₂
  have hr1_abs_pos : 0 < |r₁| := lt_of_le_of_lt (abs_nonneg _) hgt
  have hr1_ne : r₁ ≠ 0 := abs_pos.mp hr1_abs_pos
  set q := |r₂| / |r₁|
  have hq_nn : 0 ≤ q := div_nonneg (abs_nonneg _) hr1_abs_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hr1_abs_pos).mpr hgt
  let u : ℝ → ℝ := fun α => Real.sign r₁ + (N₂ / N₁) * Real.sign r₂ * q ^ (gamma α)
  have hq_tend : Tendsto (fun α => q ^ (gamma α)) (𝓝[<] 1) (𝓝 0) := by
    rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
      have hg_pos : 0 < gamma α := gamma_pos hα
      rw [← hq0, Real.zero_rpow hg_pos.ne']
    · exact (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq_lt1).comp tendsto_gamma_atTop
  have hu_tend : Tendsto u (𝓝[<] 1) (𝓝 (Real.sign r₁)) := by
    have h0 : Tendsto (fun α => (N₂ / N₁) * Real.sign r₂ * q ^ (gamma α)) (𝓝[<] 1) (𝓝 0) := by
      simpa using hq_tend.const_mul ((N₂ / N₁) * Real.sign r₂)
    simpa [u] using tendsto_const_nhds.add h0
  have hu_sgn : ∀ᶠ α in 𝓝[<] (1 : ℝ), Real.sign (u α) = Real.sign r₁ := by
    rcases lt_or_gt_of_ne hr1_ne with hneg | hpos
    · have hs : Real.sign r₁ = -1 := Real.sign_of_neg hneg
      rw [hs] at hu_tend ⊢
      filter_upwards [hu_tend.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with α hα
      exact Real.sign_of_neg hα
    · have hs : Real.sign r₁ = 1 := Real.sign_of_pos hpos
      rw [hs] at hu_tend ⊢
      filter_upwards [hu_tend.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with α hα
      exact Real.sign_of_pos hα
  have hI_eq : ∀ α < (1 : ℝ),
      I_twoway W₁ N₁ W₂ N₂ α = (N₁ * |r₁| ^ gamma α) * u α := by
    intro α _
    rw [I_twoway_rate_form hN₁ hN₂]
    have hr2_eq : |r₂| ^ gamma α = q ^ gamma α * |r₁| ^ gamma α := by
      rw [show |r₂| = q * |r₁| by dsimp [q]; field_simp [hr1_abs_pos.ne'],
          Real.mul_rpow hq_nn hr1_abs_pos.le]
    unfold signedPow
    rw [hr2_eq]
    dsimp [u]
    field_simp [hN₁.ne']
    ring
  have hZ_eq : ∀ᶠ α in 𝓝[<] (1 : ℝ),
      Z_twoway W₁ N₁ W₂ N₂ α = Real.sign r₁ * (N₁ ^ (1 - α) * |r₁| * |u α| ^ (1 - α)) := by
    filter_upwards [self_mem_nhdsWithin, hu_sgn] with α (hα : α < 1) hs_u
    have hg_pos : 0 < gamma α := gamma_pos hα
    have hfac_pos : 0 < N₁ * |r₁| ^ gamma α := mul_pos hN₁ (Real.rpow_pos_of_pos hr1_abs_pos _)
    have hI := hI_eq α hα
    have hs_I : Real.sign (I_twoway W₁ N₁ W₂ N₂ α) = Real.sign (u α) := by
      rw [hI]
      rcases lt_trichotomy (u α) 0 with hun | hu0 | hup
      · rw [Real.sign_of_neg hun, Real.sign_of_neg (mul_neg_of_pos_of_neg hfac_pos hun)]
      · simp [hu0, Real.sign_zero]
      · rw [Real.sign_of_pos hup, Real.sign_of_pos (mul_pos hfac_pos hup)]
    have habs_I : |I_twoway W₁ N₁ W₂ N₂ α| ^ (1 - α) =
        N₁ ^ (1 - α) * |r₁| * |u α| ^ (1 - α) := by
      rw [hI, abs_mul, abs_of_pos hfac_pos,
          Real.mul_rpow hfac_pos.le (abs_nonneg _),
          Real.mul_rpow hN₁.le (Real.rpow_nonneg hr1_abs_pos.le _),
          ← Real.rpow_mul hr1_abs_pos.le,
          show gamma α * (1 - α) = 1 by unfold gamma; field_simp [(sub_pos.mpr hα).ne'],
          Real.rpow_one]
    unfold Z_twoway signedPow
    rw [one_div_gamma, hs_I, hs_u, habs_I]
  have hu_abs_tend : Tendsto (fun α => |u α| ^ (1 - α)) (𝓝[<] 1) (𝓝 1) := by
    have h_abs : Tendsto (fun α => |u α|) (𝓝[<] 1) (𝓝 |Real.sign r₁|) :=
      (continuous_abs.continuousAt.tendsto).comp hu_tend
    have hsabs : |Real.sign r₁| = 1 := by
      rcases lt_or_gt_of_ne hr1_ne with hneg | hpos
      · rw [Real.sign_of_neg hneg]; norm_num
      · rw [Real.sign_of_pos hpos]; norm_num
    rw [hsabs] at h_abs
    have h_exp : Tendsto (fun α : ℝ => 1 - α) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun α : ℝ => 1 - α) 1 := continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcont_rpow : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ p.2) (1, 0) :=
      continuousAt_fst.rpow continuousAt_snd (Or.inl one_ne_zero)
    have hpair : Tendsto (fun α => (|u α|, 1 - α)) (𝓝[<] 1) (𝓝 (1, 0)) := h_abs.prodMk_nhds h_exp
    simpa using (hcont_rpow.tendsto.comp hpair)
  have hprod : Tendsto (fun α => Real.sign r₁ * (N₁ ^ (1 - α) * |r₁| * |u α| ^ (1 - α)))
      (𝓝[<] 1) (𝓝 (Real.sign r₁ * (1 * |r₁| * 1))) :=
    tendsto_const_nhds.mul (((tendsto_rpow_one_sub hN₁).mul_const |r₁|).mul hu_abs_tend)
  have hlim : Real.sign r₁ * (1 * |r₁| * 1) = r₁ := by
    calc Real.sign r₁ * (1 * |r₁| * 1) = Real.sign r₁ * |r₁| := by ring
      _ = r₁ := real_sign_mul_abs r₁
  rw [hlim] at hprod
  exact hprod.congr' (EventuallyEq.symm hZ_eq)

private lemma signedPow_cancel {r g : ℝ} (hg : 0 < g) :
    signedPow (signedPow r g) (1 / g) = r := by
  have hinv : 0 < 1 / g := one_div_pos.mpr hg
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [signedPow_neg hr]
    have hneg : -((-r) ^ g) < 0 := by linarith [Real.rpow_pos_of_pos (neg_pos.mpr hr) g]
    rw [signedPow_neg hneg, neg_neg, ← Real.rpow_mul (neg_pos.mpr hr).le,
        mul_one_div_cancel hg.ne', Real.rpow_one]
    ring
  · rw [signedPow_zero_left hg, signedPow_zero_left hinv]
  · rw [signedPow_nonneg hr.le hg,
        signedPow_nonneg (Real.rpow_nonneg hr.le g) hinv,
        ← Real.rpow_mul hr.le, mul_one_div_cancel hg.ne', Real.rpow_one]

private lemma Z_twoway_tendsto_one_left_of_scale_eq {W₁ N₁ W₂ N₂ c r : ℝ}
    (hc : 0 < c) (hI : ∀ α < (1 : ℝ), I_twoway W₁ N₁ W₂ N₂ α = c * signedPow r (gamma α)) :
    Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 r) := by
  have hev : ∀ᶠ α in 𝓝[<] (1 : ℝ), Z_twoway W₁ N₁ W₂ N₂ α = c ^ (1 - α) * r := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
    unfold Z_twoway
    rw [hI α hα, signedPow_mul_pos hc, one_div_gamma]
    rw [← one_div_gamma, signedPow_cancel (gamma_pos hα)]
  have hlim : Tendsto (fun α : ℝ => c ^ (1 - α) * r) (𝓝[<] 1) (𝓝 (1 * r)) :=
    (tendsto_rpow_one_sub hc).mul_const r
  rw [one_mul] at hlim
  exact hlim.congr' (EventuallyEq.symm hev)

/-- Sec. 5.4 (`sec:expert`, Table 5): as `α → 1⁻` (`γ → ∞`), `Z_{α,2D}` converges to the
coordinate rate `W_k / N_k` with larger absolute magnitude (covering all cases: `|r₁| > |r₂|`,
`|r₂| > |r₁|`, equal rates `r₁ = r₂`, and opposite equal-magnitude rates `r₁ = -r₂` across
`N₁ > N₂`, `N₂ > N₁`, and `N₁ = N₂`). -/
theorem Z_twoway_tendsto_one_left {W₁ N₁ W₂ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    (|W₁ / N₁| > |W₂ / N₂| →
      Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 (W₁ / N₁))) ∧
    (|W₂ / N₂| > |W₁ / N₁| →
      Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 (W₂ / N₂))) ∧
    (W₁ / N₁ = W₂ / N₂ →
      Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 (W₁ / N₁))) ∧
    (W₁ / N₁ = -(W₂ / N₂) → N₁ > N₂ →
      Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 (W₁ / N₁))) ∧
    (W₁ / N₁ = -(W₂ / N₂) → N₂ > N₁ →
      Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 (W₂ / N₂))) ∧
    (W₁ / N₁ = -(W₂ / N₂) → N₁ = N₂ →
      Tendsto (fun α => Z_twoway W₁ N₁ W₂ N₂ α) (𝓝[<] 1) (𝓝 0)) := by
  refine ⟨fun hgt => Z_twoway_tendsto_one_left_of_abs_gt hN₁ hN₂ hgt, fun hgt => ?_,
    fun heq => ?_, fun hneg hN => ?_, fun hneg hN => ?_, fun hneg hN => ?_⟩
  · have hswap : (fun α => Z_twoway W₁ N₁ W₂ N₂ α) = fun α => Z_twoway W₂ N₂ W₁ N₁ α := by
      ext α; unfold Z_twoway I_twoway; rw [add_comm]
    rw [hswap]
    exact Z_twoway_tendsto_one_left_of_abs_gt hN₂ hN₁ hgt
  · refine Z_twoway_tendsto_one_left_of_scale_eq (add_pos hN₁ hN₂) fun α _ => ?_
    rw [I_twoway_rate_form hN₁ hN₂, ← heq]
    ring
  · refine Z_twoway_tendsto_one_left_of_scale_eq (sub_pos.mpr hN) fun α _ => ?_
    rw [I_twoway_rate_form hN₁ hN₂]
    have hr2 : W₂ / N₂ = -(W₁ / N₁) := by linarith
    rw [hr2, signedPow_neg_left]
    ring
  · refine Z_twoway_tendsto_one_left_of_scale_eq (sub_pos.mpr hN) fun α _ => ?_
    rw [I_twoway_rate_form hN₁ hN₂, hneg, signedPow_neg_left]
    ring
  · have hev : ∀ᶠ α in 𝓝[<] (1 : ℝ), Z_twoway W₁ N₁ W₂ N₂ α = 0 := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : α < 1)
      have hI : I_twoway W₁ N₁ W₂ N₂ α = 0 := by
        rw [I_twoway_rate_form hN₁ hN₂, hneg, hN, signedPow_neg_left]
        ring
      unfold Z_twoway
      rw [hI, signedPow_zero_left (one_div_pos.mpr (gamma_pos hα))]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)

/-- Remark 4 (`rem:mvp`): when `N_H < N_P` and `W_P, W_H > 0`, the pitcher-to-hitter score ratio
`Z_α(W_P, N_P) / Z_α(W_H, N_H)` is strictly decreasing in `α`. -/
theorem cross_role_ratio_strictAnti {W_P N_P W_H N_H : ℝ}
    (hW_P : 0 < W_P) (hW_H : 0 < W_H) (hN_P : 0 < N_P) (hN_H : 0 < N_H) (hNP_gt : N_H < N_P) :
    StrictAnti (fun α : ℝ => Z_alpha W_P N_P α / Z_alpha W_H N_H α) := by
  intro α₁ α₂ hα
  dsimp only
  rw [cross_role_ratio_scaling hN_P hN_H hW_H.ne' (α₁ := α₁) (α₂ := α₂)]
  have hbase_pos : 0 < N_H / N_P := div_pos hN_H hN_P
  have hbase_lt : N_H / N_P < 1 := (div_lt_one hN_P).mpr hNP_gt
  have hpow_lt : (N_H / N_P) ^ (α₂ - α₁) < 1 :=
    Real.rpow_lt_one hbase_pos.le hbase_lt (sub_pos.mpr hα)
  have hratio_pos : 0 < Z_alpha W_P N_P α₁ / Z_alpha W_H N_H α₁ := by
    unfold Z_alpha; positivity
  nlinarith

/-- Appendix B (`app:twoway`): mapping the `χ²_2` tail probability back to `χ²_1` strictly
shrinks every positive threshold (`t_cal < t`). -/
theorem chi2_calibration_shrinks (v : ℝ≥0) (hv : v ≠ 0) {σ t t_cal : ℝ}
    (hσ : 0 < σ) (ht : 0 < t)
    (hmatch : (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t_cal ≤ p.1 ^ 2 / σ ^ 2} =
      (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}) :
    t_cal < t := by
  by_contra hle
  have ht_le : t ≤ t_cal := le_of_not_gt hle
  let μp : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 v)
  have hmono : μp {p | t_cal ≤ p.1 ^ 2 / σ ^ 2} ≤ μp {p | t ≤ p.1 ^ 2 / σ ^ 2} :=
    measure_mono fun p hp => ht_le.trans hp
  have hstrict := chi2_dominance_gaussian_strict v hv hσ ht
  have hlt : μp {p | t_cal ≤ p.1 ^ 2 / σ ^ 2} < μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} :=
    hmono.trans_lt hstrict
  exact hlt.ne hmatch

section NoiseAndOppSignDelta

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Section 3.3 (`sec:zstat`): persistent positive covariance (`Cov ≥ 0` with at least one
strictly positive pair) with `SD(W) = σ n^α` (`n ≥ 2`, `σ > 0`) forces `1/2 < α`. -/
theorem prop_frequentist_pos_cov_sd_gt_half {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Ω → ℝ)
    {σ α : ℝ} (hσ : 0 < σ)
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hcov_nn : ∀ i j, i ≠ j → 0 ≤ cov[w i, w j; μ])
    (hcov_pos : ∃ i j, i ≠ j ∧ 0 < cov[w i, w j; μ])
    (hsd : Real.sqrt (variance (fun ω => ∑ i, w i ω) μ) = σ * (n : ℝ) ^ α) :
    1 / 2 < α := by
  obtain ⟨i0, j0, hij, hcov0⟩ := hcov_pos
  have hrow_ge : ∀ i : Fin n, σ ^ 2 ≤ ∑ j : Fin n, cov[w i, w j; μ] := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (fun j => cov[w i, w j; μ]) (Finset.mem_univ i),
        covariance_self (hL2 i).aemeasurable, hvar i]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
      hcov_nn i j (Finset.ne_of_mem_erase hj).symm)
  have hrow_gt : σ ^ 2 < ∑ j : Fin n, cov[w i0, w j; μ] := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => cov[w i0, w j; μ]) (Finset.mem_univ i0),
        covariance_self (hL2 i0).aemeasurable, hvar i0]
    have hj0_mem : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j0⟩
    have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase i0, cov[w i0, w j; μ] :=
      hcov0.trans_le (Finset.single_le_sum
        (fun j hj => hcov_nn i0 j (Finset.ne_of_mem_erase hj).symm) hj0_mem)
    linarith
  have hvar_gt : (n : ℝ) * σ ^ 2 < variance (fun ω => ∑ i, w i ω) μ := by
    rw [variance_fun_sum hL2]
    calc (n : ℝ) * σ ^ 2
        = ∑ _i : Fin n, σ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ∑ i : Fin n, ∑ j : Fin n, cov[w i, w j; μ] :=
          Finset.sum_lt_sum (fun i _ => hrow_ge i) ⟨i0, Finset.mem_univ i0, hrow_gt⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hvar_eq : variance (fun ω => ∑ i, w i ω) μ = σ ^ 2 * (n : ℝ) ^ (2 * α) := by
    have hsq := congrArg (· ^ 2) hsd
    dsimp only at hsq
    rw [Real.sq_sqrt (variance_nonneg _ _), mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2,
        ← Real.rpow_mul hn_pos.le] at hsq
    rw [show α * ((2 : ℕ) : ℝ) = 2 * α by ring] at hsq
    exact hsq
  rw [hvar_eq, mul_comm (n : ℝ) (σ ^ 2), mul_lt_mul_iff_right₀ (sq_pos_of_pos hσ)] at hvar_gt
  conv_lhs at hvar_gt => rw [← Real.rpow_one (n : ℝ)]
  have hexp := (Real.rpow_lt_rpow_left_iff hn1).mp hvar_gt
  linarith

/-- Appendix H (`app:uncert`): under opposite-sign expectations (`μ₁ μ₂ < 0`) away from
the cancellation locus (`μ₁² / PA ≠ μ₂² / BF`), the first-order delta-method linearization of
`Z_{1/2, 2D}` at `(μ₁, μ₂)` has exact variance `((z₁² + z₂²) / |z₁² - z₂²|) σ² > σ²`. -/
theorem delta_method_Z_twoway_half_opp_sign_linear_var (W₁ W₂ : Ω → ℝ) {PA BF μ₁ μ₂ σ : ℝ}
    (h1 : MemLp W₁ 2 μ) (h2 : MemLp W₂ 2 μ)
    (huncorr : cov[W₁, W₂; μ] = 0)
    (hv1 : variance W₁ μ = PA * σ ^ 2) (hv2 : variance W₂ μ = BF * σ ^ 2)
    (hPA : 0 < PA) (hBF : 0 < BF) (hσ : 0 < σ)
    (hopp : (0 < μ₁ ∧ μ₂ < 0) ∨ (μ₁ < 0 ∧ 0 < μ₂))
    (hne : μ₁ ^ 2 / PA ≠ μ₂ ^ 2 / BF) :
    let z₁ := Z_alpha μ₁ PA (1 / 2)
    let z₂ := Z_alpha μ₂ BF (1 / 2)
    variance (fun ω =>
      fderiv ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF (1 / 2)) (μ₁, μ₂)
        (W₁ ω - μ₁, W₂ ω - μ₂)) μ =
      ((z₁ ^ 2 + z₂ ^ 2) / |z₁ ^ 2 - z₂ ^ 2|) * σ ^ 2 ∧
    σ ^ 2 < variance (fun ω =>
      fderiv ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF (1 / 2)) (μ₁, μ₂)
        (W₁ ω - μ₁, W₂ ω - μ₂)) μ := by
  intro z₁ z₂
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hz1_sq : z₁ ^ 2 = μ₁ ^ 2 / PA := by
    dsimp [z₁, Z_alpha]
    rw [div_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hPA.le]
  have hz2_sq : z₂ ^ 2 = μ₂ ^ 2 / BF := by
    dsimp [z₂, Z_alpha]
    rw [div_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hBF.le]
  have hI_eq : |I_twoway μ₁ PA μ₂ BF (1 / 2)| = |z₁ ^ 2 - z₂ ^ 2| := by
    unfold I_twoway
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hz1_sq, hz2_sq]
    rcases hopp with ⟨hμ1, hμ2⟩ | ⟨hμ1, hμ2⟩
    · rw [signedPow_nonneg hμ1.le (by norm_num), signedPow_neg hμ2, Real.rpow_two, Real.rpow_two]
      congr 1; ring
    · rw [signedPow_neg hμ1, signedPow_nonneg hμ2.le (by norm_num), Real.rpow_two, Real.rpow_two]
      rw [neg_sq, show -(μ₁ ^ 2) / PA + μ₂ ^ 2 / BF = -(μ₁ ^ 2 / PA - μ₂ ^ 2 / BF) by ring, abs_neg]
  have hdiff_pos : 0 < |z₁ ^ 2 - z₂ ^ 2| := by
    rw [hz1_sq, hz2_sq]
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hI_ne : I_twoway μ₁ PA μ₂ BF (1 / 2) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hI_eq
    linarith
  have hfd := Z_twoway_hasFDerivAt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hPA hBF hI_ne
  rw [hfd.fderiv]
  let D : ℝ := |Z_twoway μ₁ PA μ₂ BF (1 / 2)|
  have hD_eq : D = Real.sqrt |z₁ ^ 2 - z₂ ^ 2| := by
    dsimp [D]
    unfold Z_twoway signedPow
    rw [hg, show (1 : ℝ) / 2 = 1 / 2 by norm_num, abs_mul]
    have hs : |Real.sign (I_twoway μ₁ PA μ₂ BF (1 / 2))| = 1 := by
      rcases lt_or_gt_of_ne hI_ne with hn | hp
      · rw [Real.sign_of_neg hn]; norm_num
      · rw [Real.sign_of_pos hp]; norm_num
    rw [hs, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hI_eq, Real.sqrt_eq_rpow]
  have hD_pos : 0 < D := by rw [hD_eq]; exact Real.sqrt_pos.mpr hdiff_pos
  have hD_sq : D ^ 2 = |z₁ ^ 2 - z₂ ^ 2| := by rw [hD_eq, Real.sq_sqrt hdiff_pos.le]
  let c₁ : ℝ := (|μ₁| / PA) ^ (gamma (1 / 2) - 1) * D ^ (1 - gamma (1 / 2))
  let c₂ : ℝ := (|μ₂| / BF) ^ (gamma (1 / 2) - 1) * D ^ (1 - gamma (1 / 2))
  have heval : (fun ω =>
      (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (W₁ ω - μ₁, W₂ ω - μ₂)) =
      fun ω => (c₁ * W₁ ω + c₂ * W₂ ω) - (c₁ * μ₁ + c₂ * μ₂) := by
    ext ω
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hvar_eq : variance (fun ω =>
      (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (W₁ ω - μ₁, W₂ ω - μ₂)) μ = ((z₁ ^ 2 + z₂ ^ 2) / |z₁ ^ 2 - z₂ ^ 2|) * σ ^ 2 := by
    rw [heval]
    have hL2_1 : MemLp (fun ω => c₁ * W₁ ω) 2 μ := h1.const_mul c₁
    have hL2_2 : MemLp (fun ω => c₂ * W₂ ω) 2 μ := h2.const_mul c₂
    have hL2_sum : MemLp (fun ω => c₁ * W₁ ω + c₂ * W₂ ω) 2 μ := hL2_1.add hL2_2
    rw [variance_sub_const hL2_sum.aestronglyMeasurable, variance_fun_add hL2_1 hL2_2]
    have hcov : cov[fun ω => c₁ * W₁ ω, fun ω => c₂ * W₂ ω; μ] = 0 := by
      rw [covariance_const_mul_left, covariance_const_mul_right, huncorr, mul_zero, mul_zero]
    rw [hcov, variance_const_mul, variance_const_mul, hv1, hv2]
    have hc1_eq : c₁ = (|μ₁| / PA) / D := by
      dsimp [c₁]
      rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
          Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv]
    have hc2_eq : c₂ = (|μ₂| / BF) / D := by
      dsimp [c₂]
      rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 2 = -1 by norm_num,
          Real.rpow_one, Real.rpow_neg_one, ← div_eq_mul_inv]
    have hcoeff : c₁ ^ 2 * PA + c₂ ^ 2 * BF = (z₁ ^ 2 + z₂ ^ 2) / |z₁ ^ 2 - z₂ ^ 2| := by
      rw [hc1_eq, hc2_eq, div_pow, div_pow, div_pow, div_pow, sq_abs μ₁, sq_abs μ₂, hD_sq]
      have hPAne : PA ≠ 0 := hPA.ne'
      have hBFne : BF ≠ 0 := hBF.ne'
      have hDne : |z₁ ^ 2 - z₂ ^ 2| ≠ 0 := hdiff_pos.ne'
      rw [hz1_sq, hz2_sq]
      field_simp [hPAne, hBFne, hDne]
    calc c₁ ^ 2 * (PA * σ ^ 2) + 2 * 0 + c₂ ^ 2 * (BF * σ ^ 2)
        = (c₁ ^ 2 * PA + c₂ ^ 2 * BF) * σ ^ 2 := by ring
      _ = ((z₁ ^ 2 + z₂ ^ 2) / |z₁ ^ 2 - z₂ ^ 2|) * σ ^ 2 := by rw [hcoeff]
  refine ⟨hvar_eq, ?_⟩
  rw [hvar_eq]
  have hz1_ne : z₁ ≠ 0 := by
    dsimp [z₁, Z_alpha]
    rcases hopp with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact div_ne_zero h1'.ne' (Real.rpow_pos_of_pos hPA _).ne'
    · exact div_ne_zero h1'.ne (Real.rpow_pos_of_pos hPA _).ne'
  have hz2_ne : z₂ ≠ 0 := by
    dsimp [z₂, Z_alpha]
    rcases hopp with ⟨_, h2'⟩ | ⟨_, h2'⟩
    · exact div_ne_zero h2'.ne (Real.rpow_pos_of_pos hBF _).ne'
    · exact div_ne_zero h2'.ne' (Real.rpow_pos_of_pos hBF _).ne'
  have hmult_gt : 1 < (z₁ ^ 2 + z₂ ^ 2) / |z₁ ^ 2 - z₂ ^ 2| := by
    rw [one_lt_div hdiff_pos]
    have h1p : 0 < z₁ ^ 2 := sq_pos_of_ne_zero hz1_ne
    have h2p : 0 < z₂ ^ 2 := sq_pos_of_ne_zero hz2_ne
    rcases abs_cases (z₁ ^ 2 - z₂ ^ 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  calc σ ^ 2 = 1 * σ ^ 2 := (one_mul _).symm
    _ < ((z₁ ^ 2 + z₂ ^ 2) / |z₁ ^ 2 - z₂ ^ 2|) * σ ^ 2 :=
        mul_lt_mul_of_pos_right hmult_gt (sq_pos_of_pos hσ)

end NoiseAndOppSignDelta

/-! ### 15.11 Proposition 1 Discrete Decline-Phase Behavior (`prop:alpha`, Sec. 3.1) -/

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): for `0 < W`, `0 < N`, `0 < ΔN`, `α ∈ (0, 1]`,
and any non-positive marginal block (`r_marg ≤ 0`), `Z_α` strictly decreases. -/
theorem prop_alpha_discrete_nonpos_lt {W N ΔN α r_marg : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hΔN : 0 < ΔN) (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : r_marg ≤ 0) :
    Z_alpha (W + r_marg * ΔN) (N + ΔN) α < Z_alpha W N α := by
  have _ : α ≤ 1 := hα1
  have hN_add : 0 < N + ΔN := by linarith
  have hpow_pos : 0 < N ^ α := Real.rpow_pos_of_pos hN α
  have hpow_add_pos : 0 < (N + ΔN) ^ α := Real.rpow_pos_of_pos hN_add α
  have hpow_lt : N ^ α < (N + ΔN) ^ α :=
    Real.rpow_lt_rpow hN.le (by linarith) hα0
  have hnum_le : W + r_marg * ΔN ≤ W := by
    nlinarith
  unfold Z_alpha
  calc (W + r_marg * ΔN) / (N + ΔN) ^ α
      ≤ W / (N + ΔN) ^ α := div_le_div_of_nonneg_right hnum_le hpow_add_pos.le
    _ < W / N ^ α := div_lt_div_of_pos_left hW hpow_pos hpow_lt

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): for `α ∈ (0, 1)` and `0 < N`, the discrete
relative threshold `((1 + ΔN / N) ^ α - 1) / (ΔN / N)` shrinks to `0` as `ΔN → ∞`. -/
theorem prop_alpha_discrete_threshold_tendsto_zero {N α : ℝ}
    (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ΔN => ((1 + ΔN / N) ^ α - 1) / (ΔN / N)) atTop (𝓝 0) := by
  have hx_tend : Tendsto (fun x : ℝ => ((1 + x) ^ α - 1) / x) atTop (𝓝 0) := by
    have hnonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ ((1 + x) ^ α - 1) / x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1x : 1 < 1 + x := by linarith
      have hpow : 1 < (1 + x) ^ α := Real.one_lt_rpow h1x hα0
      exact div_nonneg (sub_nonneg.mpr hpow.le) hx.le
    have hle : ∀ᶠ x : ℝ in atTop, ((1 + x) ^ α - 1) / x ≤ (2 : ℝ) ^ α * x ^ (α - 1) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have h1x_le : 1 + x ≤ 2 * x := by linarith
      have hpow_le : (1 + x) ^ α ≤ (2 * x) ^ α :=
        Real.rpow_le_rpow (by linarith) h1x_le hα0.le
      have hpow_mul : (2 * x) ^ α = (2 : ℝ) ^ α * x ^ α :=
        Real.mul_rpow (by norm_num) hx_pos.le
      have hsub_le : (1 + x) ^ α - 1 ≤ (2 : ℝ) ^ α * x ^ α := by linarith
      calc ((1 + x) ^ α - 1) / x
          ≤ ((2 : ℝ) ^ α * x ^ α) / x := div_le_div_of_nonneg_right hsub_le hx_pos.le
        _ = (2 : ℝ) ^ α * (x ^ α / x) := by ring
        _ = (2 : ℝ) ^ α * x ^ (α - 1) := by rw [Real.rpow_sub hx_pos, Real.rpow_one]
    have hdom : Tendsto (fun x : ℝ => (2 : ℝ) ^ α * x ^ (α - 1)) atTop (𝓝 0) := by
      have hexp : 0 < 1 - α := sub_pos.mpr hα1
      have hpow_atTop : Tendsto (fun x : ℝ => x ^ (1 - α)) atTop atTop :=
        tendsto_rpow_atTop hexp
      have hinv : Tendsto (fun x : ℝ => (x ^ (1 - α))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hpow_atTop
      have hneg_pow : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop (𝓝 0) := by
        refine hinv.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_neg hx.le]
        congr 1
        ring
      simpa using hneg_pow.const_mul ((2 : ℝ) ^ α)
    exact squeeze_zero' hnonneg hle hdom
  have hdiv : Tendsto (fun ΔN : ℝ => ΔN / N) atTop atTop := by
    have h : Tendsto (fun ΔN : ℝ => ΔN * N⁻¹) atTop atTop :=
      tendsto_id.atTop_mul_const (inv_pos.mpr hN)
    simpa [div_eq_mul_inv] using h
  exact hx_tend.comp hdiv

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): for `0 < W`, `0 < N`, `α ∈ (0, 1)`, and any fixed
positive marginal rate `0 < r_marg` (even when `r_marg < α * (W / N)`), a sufficiently long
block `ΔN` eventually raises `Z_α` above its pre-block value. -/
theorem prop_alpha_discrete_fixed_pos_eventually_gt {W N α r_marg : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r_marg) :
    ∀ᶠ ΔN in atTop, Z_alpha W N α < Z_alpha (W + r_marg * ΔN) (N + ΔN) α := by
  have hr_bar : 0 < W / N := div_pos hW hN
  have hev : ∀ᶠ ΔN : ℝ in atTop,
      ((1 + ΔN / N) ^ α - 1) / (ΔN / N) < r_marg / (W / N) :=
    (prop_alpha_discrete_threshold_tendsto_zero hN hα0 hα1).eventually
      (Iio_mem_nhds (div_pos hr hr_bar))
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with ΔN hlt hΔN
  have hdiv : (r_marg * ΔN) / ΔN = r_marg := mul_div_cancel_right₀ r_marg hΔN.ne'
  have hthresh : (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) < r_marg :=
    (lt_div_iff₀ hr_bar).mp hlt
  exact (prop_alpha_discrete_iff hN hΔN).mpr (by rw [hdiv]; exact hthresh)

/-! ### 15.12 Adversarial Audit Additions: Shrinkage, Discrete Threshold Crossover, Concordance/AUC, OLS Residual Variance, Two-Way Orthant Rounding, One-Sided χ² Calibration, and Benchmarks -/

/-- Sec. 1 Eq. (3): the convex combination weights in `r_EB` are strictly positive (`N/(N+N₀) > 0`)
and non-negative (`N₀/(N+N₀) ≥ 0`), and when `N₀ > 0` and `W/N ≠ r₀`, `r_EB` strictly shrinks
the distance to the prior `r₀`. -/
theorem r_EB_convex_weights_nonneg {N N₀ : ℝ} (hN : 0 < N) (hN₀ : 0 ≤ N₀) :
    0 < N / (N + N₀) ∧ 0 ≤ N₀ / (N + N₀) ∧ N / (N + N₀) + N₀ / (N + N₀) = 1 := by
  have hsum : 0 < N + N₀ := by linarith
  refine ⟨div_pos hN hsum, div_nonneg hN₀ hsum.le, ?_⟩
  field_simp [hsum.ne']

theorem r_EB_shrinks_dist {W N N₀ r₀ : ℝ} (hN : 0 < N) (hN₀ : 0 < N₀) (hne : W / N ≠ r₀) :
    |r_EB W N N₀ r₀ - r₀| = (N / (N + N₀)) * |W / N - r₀| ∧
      |r_EB W N N₀ r₀ - r₀| < |W / N - r₀| := by
  have hsum : 0 < N + N₀ := by linarith
  have hdiff : r_EB W N N₀ r₀ - r₀ = (N / (N + N₀)) * (W / N - r₀) := by
    unfold r_EB
    field_simp [hN.ne', hsum.ne']
    ring
  have hweight_pos : 0 < N / (N + N₀) := div_pos hN hsum
  have hweight_lt : N / (N + N₀) < 1 := (div_lt_one hsum).mpr (by linarith)
  have heq : |r_EB W N N₀ r₀ - r₀| = (N / (N + N₀)) * |W / N - r₀| := by
    rw [hdiff, abs_mul, abs_of_pos hweight_pos]
  have hdist_pos : 0 < |W / N - r₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith

/-- Prop. 1 (`prop:alpha`, Eq. 6): discrete threshold equivalence for strict decrease and tie. -/
theorem prop_alpha_discrete_lt_iff {W N ΔW ΔN α : ℝ} (hN : 0 < N) (hΔN : 0 < ΔN) :
    Z_alpha (W + ΔW) (N + ΔN) α < Z_alpha W N α ↔
      ΔW / ΔN < (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) := by
  unfold Z_alpha
  have hN_add : 0 < N + ΔN := by linarith
  have hpowN : 0 < N ^ α := Real.rpow_pos_of_pos hN α
  have hpowN_add : 0 < (N + ΔN) ^ α := Real.rpow_pos_of_pos hN_add α
  have hratio : (N + ΔN) / N = 1 + ΔN / N := by field_simp [hN.ne']
  have hpow_ratio : (N + ΔN) ^ α / N ^ α = (1 + ΔN / N) ^ α := by
    rw [← Real.div_rpow hN_add.le hN.le, hratio]
  have hrhs :
      (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) =
        (((N + ΔN) ^ α / N ^ α - 1) * W) / ΔN := by
    rw [hpow_ratio]
    field_simp [hN.ne', hΔN.ne']
  rw [hrhs, div_lt_div_iff₀ hpowN_add hpowN, div_lt_div_iff₀ hΔN hΔN]
  have hmul :
      (W + ΔW) * N ^ α < W * (N + ΔN) ^ α ↔
        ΔW < ((N + ΔN) ^ α / N ^ α - 1) * W := by
    calc (W + ΔW) * N ^ α < W * (N + ΔN) ^ α
        ↔ ((W + ΔW) * N ^ α) / N ^ α < (W * (N + ΔN) ^ α) / N ^ α :=
          (div_lt_div_iff_of_pos_right hpowN).symm
      _ ↔ W + ΔW < ((N + ΔN) ^ α / N ^ α) * W := by
          field_simp [hpowN.ne']
      _ ↔ ΔW < ((N + ΔN) ^ α / N ^ α - 1) * W := by
          constructor <;> intro h <;> linarith
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul.trans (mul_lt_mul_iff_left₀ hΔN).symm

theorem prop_alpha_discrete_eq_iff {W N ΔW ΔN α : ℝ} (hN : 0 < N) (hΔN : 0 < ΔN) :
    Z_alpha (W + ΔW) (N + ΔN) α = Z_alpha W N α ↔
      ΔW / ΔN = (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((prop_alpha_discrete_lt_iff hN hΔN).mpr hlt).ne heq
    · exact ((prop_alpha_discrete_iff hN hΔN).mpr hgt).ne' heq
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((prop_alpha_discrete_lt_iff hN hΔN).mp hlt).ne heq
    · exact ((prop_alpha_discrete_iff hN hΔN).mp hgt).ne' heq

/-- Prop. 1 (`prop:alpha`, Eq. 6): right-hand Taylor expansion scaled by `r̄ = W / N` in terms of `ΔN`. -/
theorem prop_alpha_taylor_scaled_isBigO {W N α : ℝ} (hN : 0 < N) :
    (fun ΔN : ℝ =>
        (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) -
          (α - α * (1 - α) / 2 * (ΔN / N)) * (W / N))
      =O[𝓝[>] (0 : ℝ)] (fun ΔN : ℝ => (ΔN / N) ^ 2) := by
  have hdiv : Tendsto (fun ΔN : ℝ => ΔN / N) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ΔN : ℝ => ΔN / N) 0 := continuousAt_id.div_const N
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun ΔN (hΔN : 0 < ΔN) => div_pos hΔN hN
  have hcomp := ((prop_alpha_taylor_isBigO_nhdsGT α).comp_tendsto hdiv).const_mul_left (W / N)
  refine hcomp.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun ΔN => ?_
  dsimp [Function.comp_def]
  ring

/-- Prop. 1 (`prop:alpha`, Sec. 3.1): as `x → 0` (`x ≠ 0`), the discrete threshold factor
`((1 + x)^α - 1) / x` converges to the continuous exponent `α`. -/
theorem prop_alpha_discrete_threshold_tendsto_continuous (α : ℝ) :
    Tendsto (fun x : ℝ => ((1 + x) ^ α - 1) / x) (𝓝[≠] 0) (𝓝 α) := by
  have hd_base : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
  have hd_pow : HasDerivAt (fun x : ℝ => (1 + x) ^ α) α 0 := by
    simpa using hd_base.rpow_const (p := α) (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))
  have hslope := hd_pow.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp [div_eq_inv_mul]

/-- Prop. 1 (`prop:alpha`, Sec. 3.1): for `α ∈ (0, 1)`, the discrete relative threshold
`x ↦ ((1 + x)^α - 1) / x` is strictly decreasing on `(0, ∞)`. -/
theorem prop_alpha_discrete_threshold_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun x : ℝ => ((1 + x) ^ α - 1) / x) (Ioi 0) := by
  let h : ℝ → ℝ := fun t => (1 + t) ^ (1 - α) - (1 + (1 - α) * t)
  have hh_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h ((1 - α) * ((1 + t) ^ (-α) - 1)) t := by
    intro t (ht : 0 ≤ t)
    have hpos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => (1 + u) ^ (1 - α))
        ((1 - α) * (1 + t) ^ ((1 - α) - 1)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const
        (p := 1 - α) (Or.inl hpos.ne')
    have hd2 : HasDerivAt (fun u : ℝ => 1 + (1 - α) * u) (1 - α) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (1 - α)) using 1
      simp
    convert hd1.sub hd2 using 1
    rw [show (1 - α) - 1 = -α by ring]
    ring
  have hh_anti : StrictAntiOn h (Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (f' := fun t => (1 - α) * ((1 + t) ^ (-α) - 1))
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hh_deriv t (Set.mem_Ioi.mp ht).le).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have h1t : 1 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      have hpow_lt : (1 + t) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1t (neg_lt_zero.mpr hα0)
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hα1) (sub_neg.mpr hpow_lt)
  have hbern : ∀ x : ℝ, 0 < x → (1 + x) ^ (1 - α) < 1 + (1 - α) * x := by
    intro x hx
    have hlt := hh_anti (Set.left_mem_Ici) hx.le hx
    have h0 : h 0 = 0 := by simp [h]
    rw [h0] at hlt
    exact sub_neg.mp hlt
  let g : ℝ → ℝ := fun x => ((1 + x) ^ α - 1) / x
  let g' : ℝ → ℝ := fun x => (1 - (1 + x) ^ (α - 1) * (1 + (1 - α) * x)) / x ^ 2
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x (hx : 0 < x)
    have hpos : 0 < 1 + x := by linarith
    have hd_num : HasDerivAt (fun t : ℝ => (1 + t) ^ α - 1) (α * (1 + x) ^ (α - 1)) x := by
      simpa using (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const
        (p := α) (Or.inl hpos.ne')).sub_const 1
    have hdiv := hd_num.div (hasDerivAt_id x) hx.ne'
    convert hdiv using 1
    have hpow_split : (1 + x) ^ α = (1 + x) ^ (α - 1) * (1 + x) := by
      calc (1 + x) ^ α = (1 + x) ^ ((α - 1) + 1) := by congr 1; ring
        _ = (1 + x) ^ (α - 1) * (1 + x) ^ (1 : ℝ) := Real.rpow_add hpos _ _
        _ = (1 + x) ^ (α - 1) * (1 + x) := by rw [Real.rpow_one]
    dsimp [g']
    rw [hpow_split]
    ring
  show StrictAntiOn g (Ioi 0)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0) (f' := g')
    (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hg_deriv x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have h1x : 0 < 1 + x := by linarith
    have hpow_pos : 0 < (1 + x) ^ (α - 1) := Real.rpow_pos_of_pos h1x _
    have hmul : (1 + x) ^ (α - 1) * (1 + x) ^ (1 - α) = 1 := by
      rw [← Real.rpow_add h1x, show (α - 1) + (1 - α) = 0 by ring, Real.rpow_zero]
    have hlt1 : 1 < (1 + x) ^ (α - 1) * (1 + (1 - α) * x) := by
      calc 1 = (1 + x) ^ (α - 1) * (1 + x) ^ (1 - α) := hmul.symm
        _ < (1 + x) ^ (α - 1) * (1 + (1 - α) * x) :=
            mul_lt_mul_of_pos_left (hbern x hx_pos) hpow_pos
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt1) (sq_pos_of_pos hx_pos)

/-- Prop. 1 (`prop:alpha`, Sec. 3.1): for `0 < W, 0 < N, α ∈ (0, 1)`, a positive rate
`r_marg < α * (W / N)` strictly lowers `Z_α` over short blocks (`ΔN → 0⁺`). -/
theorem prop_alpha_discrete_short_block_lt {W N α r_marg : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1) (hr : r_marg < α * (W / N)) :
    ∀ᶠ ΔN in 𝓝[>] 0, Z_alpha (W + r_marg * ΔN) (N + ΔN) α < Z_alpha W N α := by
  have _ := hα0
  have _ := hα1
  have hr_bar : 0 < W / N := div_pos hW hN
  have hdiv_tend : Tendsto (fun ΔN : ℝ => ΔN / N) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ΔN : ℝ => ΔN / N) 0 := continuousAt_id.div_const N
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun ΔN (hΔN : 0 < ΔN) => (div_pos hΔN hN).ne'
  have hthresh_tend :
      Tendsto (fun ΔN : ℝ => (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N))
        (𝓝[>] 0) (𝓝 (α * (W / N))) :=
    ((prop_alpha_discrete_threshold_tendsto_continuous α).comp hdiv_tend).mul_const (W / N)
  have hev_thresh :
      ∀ᶠ ΔN in 𝓝[>] 0, r_marg < (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) :=
    hthresh_tend.eventually (Ioi_mem_nhds hr)
  filter_upwards [hev_thresh, self_mem_nhdsWithin] with ΔN hlt (hΔN : 0 < ΔN)
  have hrate : (r_marg * ΔN) / ΔN = r_marg := mul_div_cancel_right₀ r_marg hΔN.ne'
  exact (prop_alpha_discrete_lt_iff hN hΔN).mpr (by rw [hrate]; exact hlt)

/-- Prop. 1 (`prop:alpha`, Sec. 3.1): for `0 < W, 0 < N, α ∈ (0, 1)`, and `0 < r_marg < α * (W / N)`,
there is a unique crossover block size `ΔN_* > 0` below which `Z_α` drops, at which it ties,
and above which it rises. -/
theorem prop_alpha_discrete_crossover_unique {W N α r_marg : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hα0 : 0 < α) (hα1 : α < 1)
    (hr_pos : 0 < r_marg) (hr_lt : r_marg < α * (W / N)) :
    ∃! ΔN_star : ℝ, 0 < ΔN_star ∧
      (∀ ΔN, 0 < ΔN → ΔN < ΔN_star → Z_alpha (W + r_marg * ΔN) (N + ΔN) α < Z_alpha W N α) ∧
      Z_alpha (W + r_marg * ΔN_star) (N + ΔN_star) α = Z_alpha W N α ∧
      (∀ ΔN, ΔN_star < ΔN → Z_alpha W N α < Z_alpha (W + r_marg * ΔN) (N + ΔN) α) := by
  let g : ℝ → ℝ := fun x => ((1 + x) ^ α - 1) / x
  have hr_bar : 0 < W / N := div_pos hW hN
  let q : ℝ := r_marg / (W / N)
  have hq_pos : 0 < q := div_pos hr_pos hr_bar
  have hq_lt : q < α := (div_lt_iff₀ hr_bar).mpr hr_lt
  have h_small : ∃ a > 0, q < g a := by
    have hev : ∀ᶠ x in 𝓝[>] 0, q < g x :=
      ((prop_alpha_discrete_threshold_tendsto_continuous α).mono_left
        (nhdsWithin_mono 0 fun _ hx => (lt_of_lt_of_le hx le_rfl).ne')).eventually
          (Ioi_mem_nhds hq_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hmem⟩ := hev
    refine ⟨δ / 2, half_pos hδ, hmem ?_ (half_pos hδ)⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨a, ha_pos, ha_gt⟩ := h_small
  have h_large : ∃ b > a, g b < q := by
    have htend : Tendsto g atTop (𝓝 0) := by
      have h1 := prop_alpha_discrete_threshold_tendsto_zero zero_lt_one hα0 hα1
      simpa [g, div_one] using h1
    have hev : ∀ᶠ b in atTop, g b < q := htend.eventually (Iio_mem_nhds hq_pos)
    rw [eventually_atTop] at hev
    obtain ⟨B, hB⟩ := hev
    refine ⟨max (a + 1) B, by linarith [le_max_left (a + 1) B], hB _ (le_max_right (a + 1) B)⟩
  obtain ⟨b, hab, hb_lt⟩ := h_large
  have hg_cont : ContinuousOn g (Icc a b) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have h1x : 0 < 1 + x := by linarith
    exact (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl h1x.ne')).sub
      continuousAt_const |>.div continuousAt_id hx_pos.ne').continuousWithinAt
  have hmem_Icc : q ∈ Icc (g b) (g a) := ⟨hb_lt.le, ha_gt.le⟩
  obtain ⟨x_star, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab.le hg_cont hmem_Icc
  have hx_pos : 0 < x_star := lt_of_lt_of_le ha_pos hx_mem.1
  have hg_anti := prop_alpha_discrete_threshold_strictAnti hα0 hα1
  refine ⟨N * x_star, ⟨mul_pos hN hx_pos, ?_, ?_, ?_⟩, ?_⟩
  · intro ΔN hΔN_pos hΔN_lt
    have hx_lt : ΔN / N < x_star := (div_lt_iff₀ hN).mpr (by linarith)
    have hgt : q < g (ΔN / N) := by
      rw [← hx_eq]
      exact hg_anti (div_pos hΔN_pos hN) hx_pos hx_lt
    have hrate : (r_marg * ΔN) / ΔN = r_marg := mul_div_cancel_right₀ r_marg hΔN_pos.ne'
    have hthresh : r_marg < g (ΔN / N) * (W / N) := (div_lt_iff₀ hr_bar).mp hgt
    exact (prop_alpha_discrete_lt_iff hN hΔN_pos).mpr (by rw [hrate]; exact hthresh)
  · have hΔN_pos : 0 < N * x_star := mul_pos hN hx_pos
    have hrate : (r_marg * (N * x_star)) / (N * x_star) = r_marg :=
      mul_div_cancel_right₀ r_marg hΔN_pos.ne'
    have hdiv : (N * x_star) / N = x_star := mul_div_cancel_left₀ x_star hN.ne'
    have hthresh : r_marg = g ((N * x_star) / N) * (W / N) := by
      rw [hdiv, hx_eq]
      dsimp [q]
      field_simp [hr_bar.ne']
    exact (prop_alpha_discrete_eq_iff hN hΔN_pos).mpr (by rw [hrate]; exact hthresh)
  · intro ΔN hΔN_gt
    have hΔN_pos : 0 < ΔN := lt_trans (mul_pos hN hx_pos) hΔN_gt
    have hx_gt : x_star < ΔN / N := (lt_div_iff₀ hN).mpr (by linarith)
    have hlt : g (ΔN / N) < q := by
      rw [← hx_eq]
      exact hg_anti hx_pos (div_pos hΔN_pos hN) hx_gt
    have hrate : (r_marg * ΔN) / ΔN = r_marg := mul_div_cancel_right₀ r_marg hΔN_pos.ne'
    have hthresh : g (ΔN / N) * (W / N) < r_marg := (lt_div_iff₀ hr_bar).mp hlt
    exact (prop_alpha_discrete_iff hN hΔN_pos).mpr (by rw [hrate]; exact hthresh)
  · intro ΔN' ⟨hΔN'_pos, _, heq', _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hx_lt : ΔN' / N < x_star := (div_lt_iff₀ hN).mpr (by linarith)
      have hgt' : q < g (ΔN' / N) := by rw [← hx_eq]; exact hg_anti (div_pos hΔN'_pos hN) hx_pos hx_lt
      have hrate : (r_marg * ΔN') / ΔN' = r_marg := mul_div_cancel_right₀ r_marg hΔN'_pos.ne'
      have hthresh : r_marg < g (ΔN' / N) * (W / N) := (div_lt_iff₀ hr_bar).mp hgt'
      have hlt_z : Z_alpha (W + r_marg * ΔN') (N + ΔN') α < Z_alpha W N α :=
        (prop_alpha_discrete_lt_iff hN hΔN'_pos).mpr (by rw [hrate]; exact hthresh)
      exact absurd heq' hlt_z.ne
    · have hx_gt : x_star < ΔN' / N := (lt_div_iff₀ hN).mpr (by linarith)
      have hlt' : g (ΔN' / N) < q := by rw [← hx_eq]; exact hg_anti hx_pos (div_pos hΔN'_pos hN) hx_gt
      have hrate : (r_marg * ΔN') / ΔN' = r_marg := mul_div_cancel_right₀ r_marg hΔN'_pos.ne'
      have hthresh : g (ΔN' / N) * (W / N) < r_marg := (lt_div_iff₀ hr_bar).mp hlt'
      have hgt_z : Z_alpha W N α < Z_alpha (W + r_marg * ΔN') (N + ΔN') α :=
        (prop_alpha_discrete_iff hN hΔN'_pos).mpr (by rw [hrate]; exact hthresh)
      exact absurd heq' hgt_z.ne'

section TargetConcordance

/-- Sec. 3.2 (`sec:target`): conditional-independence log expectation directly in terms of
`Z_alpha W N (1 - β / κ)` and order equivalence for `0 < κ`. -/
theorem prop_target_forecast_indep_z_alpha {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r_f N_f : Ω → ℝ) {W N c₁ c₂ κ β : ℝ}
    (hW : 0 < W) (hN : 0 < N) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hκ : κ ≠ 0)
    (hindep : IndepFun r_f N_f μ)
    (hr_meas : AEStronglyMeasurable r_f μ) (hN_meas : AEStronglyMeasurable N_f μ)
    (hr_mean : ∫ ω, r_f ω ∂μ = c₁ * (W / N) ^ κ)
    (hN_mean : ∫ ω, N_f ω ∂μ = c₂ * N ^ β) :
    Real.log (∫ ω, r_f ω * N_f ω ∂μ) =
      κ * Real.log (Z_alpha W N (1 - β / κ)) + Real.log (c₁ * c₂) := by
  have hlog := (prop_target_forecast_indep_expectation r_f N_f hW hN hc₁ hc₂
    hindep hr_meas hN_meas hr_mean hN_mean).2
  have hZ : Real.log (Z_alpha W N (1 - β / κ)) = Real.log W - (1 - β / κ) * Real.log N := by
    unfold Z_alpha
    rw [Real.log_div hW.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN]
  rw [hlog, hZ]
  field_simp [hκ]
  ring

private noncomputable def pairConc (W₁ N₁ W₂ N₂ α : ℝ) : ℝ :=
  if Z_alpha W₁ N₁ α > Z_alpha W₂ N₂ α then 1
  else if Z_alpha W₁ N₁ α = Z_alpha W₂ N₂ α then (1 / 2 : ℝ)
  else 0

private lemma pairConc_unimodal_of_star {W₁ N₁ W₂ N₂ α_star : ℝ}
    (hW₁ : 0 < W₁) (hN₁ : 0 < N₁) (hW₂ : 0 < W₂) (hN₂ : 0 < N₂)
    (hstar : Z_alpha W₁ N₁ α_star > Z_alpha W₂ N₂ α_star) :
    MonotoneOn (pairConc W₁ N₁ W₂ N₂) (Iic α_star) ∧
      AntitoneOn (pairConc W₁ N₁ W₂ N₂) (Ici α_star) ∧
      pairConc W₁ N₁ W₂ N₂ α_star = 1 := by
  have h_gt_iff : ∀ α, Z_alpha W₁ N₁ α > Z_alpha W₂ N₂ α ↔
      Real.log W₁ - Real.log W₂ > α * (Real.log N₁ - Real.log N₂) := by
    intro α
    have hZ1 : 0 < Z_alpha W₁ N₁ α := by unfold Z_alpha; positivity
    have hZ2 : 0 < Z_alpha W₂ N₂ α := by unfold Z_alpha; positivity
    rw [gt_iff_lt, ← Real.log_lt_log_iff hZ2 hZ1]
    unfold Z_alpha
    rw [Real.log_div hW₁.ne' (Real.rpow_pos_of_pos hN₁ _).ne', Real.log_rpow hN₁,
        Real.log_div hW₂.ne' (Real.rpow_pos_of_pos hN₂ _).ne', Real.log_rpow hN₂]
    constructor <;> intro h <;> linarith
  have h_eq_iff : ∀ α, Z_alpha W₁ N₁ α = Z_alpha W₂ N₂ α ↔
      Real.log W₁ - Real.log W₂ = α * (Real.log N₁ - Real.log N₂) := by
    intro α
    have hZ1 : 0 < Z_alpha W₁ N₁ α := by unfold Z_alpha; positivity
    have hZ2 : 0 < Z_alpha W₂ N₂ α := by unfold Z_alpha; positivity
    rw [← Real.log_injOn_pos.eq_iff hZ1 hZ2]
    unfold Z_alpha
    rw [Real.log_div hW₁.ne' (Real.rpow_pos_of_pos hN₁ _).ne', Real.log_rpow hN₁,
        Real.log_div hW₂.ne' (Real.rpow_pos_of_pos hN₂ _).ne', Real.log_rpow hN₂]
    constructor <;> intro h <;> linarith
  have hpc_star : pairConc W₁ N₁ W₂ N₂ α_star = 1 := by
    unfold pairConc; rw [if_pos hstar]
  have hstar_lin : α_star * (Real.log N₁ - Real.log N₂) < Real.log W₁ - Real.log W₂ :=
    (h_gt_iff α_star).mp hstar
  have hpair_le : ∀ {a b : ℝ},
      (Z_alpha W₁ N₁ b > Z_alpha W₂ N₂ b → Z_alpha W₁ N₁ a > Z_alpha W₂ N₂ a) →
      (Z_alpha W₁ N₁ b ≥ Z_alpha W₂ N₂ b → Z_alpha W₁ N₁ a ≥ Z_alpha W₂ N₂ a) →
      pairConc W₁ N₁ W₂ N₂ b ≤ pairConc W₁ N₁ W₂ N₂ a := by
    intro a b hgt hge
    unfold pairConc
    rcases lt_trichotomy (Z_alpha W₁ N₁ a) (Z_alpha W₂ N₂ a) with ha_lt | ha_eq | ha_gt <;>
      rcases lt_trichotomy (Z_alpha W₁ N₁ b) (Z_alpha W₂ N₂ b) with hb_lt | hb_eq | hb_gt
    · simp [not_lt.mpr ha_lt.le, ha_lt.ne, not_lt.mpr hb_lt.le, hb_lt.ne]
    · simp [not_lt.mpr ha_lt.le, ha_lt.ne, hb_eq]
      exact absurd (hge hb_eq.ge) (not_le.mpr ha_lt)
    · simp [not_lt.mpr ha_lt.le, ha_lt.ne, hb_gt]
      exact absurd (hgt hb_gt) (not_lt.mpr ha_lt.le)
    · simp [ha_eq, not_lt.mpr hb_lt.le, hb_lt.ne]
    · simp [ha_eq, hb_eq]
    · simp [ha_eq, hb_gt]
      exact absurd (hgt hb_gt) (not_lt.mpr ha_eq.le)
    · simp [ha_gt, not_lt.mpr hb_lt.le, hb_lt.ne]
    · simp [ha_gt, hb_eq]; norm_num
    · simp [ha_gt, hb_gt]
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_, hpc_star⟩
  · rcases lt_trichotomy (Real.log N₁ - Real.log N₂) 0 with hdz | hdz | hdz
    · refine hpair_le ?_ ?_
      · intro ha_gt
        have ha_lin := (h_gt_iff a).mp ha_gt
        have hmul : b * (Real.log N₁ - Real.log N₂) ≤ a * (Real.log N₁ - Real.log N₂) :=
          mul_le_mul_of_nonpos_right hab hdz.le
        exact (h_gt_iff b).mpr (by linarith)
      · intro ha_ge
        rcases eq_or_lt_of_le ha_ge with ha_eq | ha_gt
        · have ha_lin := (h_eq_iff a).mp ha_eq.symm
          have hba : b * (Real.log N₁ - Real.log N₂) ≤ a * (Real.log N₁ - Real.log N₂) :=
            mul_le_mul_of_nonpos_right hab hdz.le
          rcases eq_or_lt_of_le hba with heq | hlt
          · exact ((h_eq_iff b).mpr (by linarith)).symm.le
          · exact ((h_gt_iff b).mpr (by linarith)).le
        · have ha_lin := (h_gt_iff a).mp ha_gt
          have hmul : b * (Real.log N₁ - Real.log N₂) ≤ a * (Real.log N₁ - Real.log N₂) :=
            mul_le_mul_of_nonpos_right hab hdz.le
          exact ((h_gt_iff b).mpr (by linarith)).le
    · have hlog_pos : 0 < Real.log W₁ - Real.log W₂ := by
        rw [hdz, mul_zero] at hstar_lin; exact hstar_lin
      have ha_gt : Z_alpha W₁ N₁ a > Z_alpha W₂ N₂ a := (h_gt_iff a).mpr (by rw [hdz, mul_zero]; exact hlog_pos)
      have hb_gt : Z_alpha W₁ N₁ b > Z_alpha W₂ N₂ b := (h_gt_iff b).mpr (by rw [hdz, mul_zero]; exact hlog_pos)
      unfold pairConc; rw [if_pos ha_gt, if_pos hb_gt]
    · have hma : a * (Real.log N₁ - Real.log N₂) ≤ α_star * (Real.log N₁ - Real.log N₂) :=
        mul_le_mul_of_nonneg_right ha hdz.le
      have hmb : b * (Real.log N₁ - Real.log N₂) ≤ α_star * (Real.log N₁ - Real.log N₂) :=
        mul_le_mul_of_nonneg_right hb hdz.le
      have ha_gt : Z_alpha W₁ N₁ a > Z_alpha W₂ N₂ a := (h_gt_iff a).mpr (by linarith)
      have hb_gt : Z_alpha W₁ N₁ b > Z_alpha W₂ N₂ b := (h_gt_iff b).mpr (by linarith)
      unfold pairConc; rw [if_pos ha_gt, if_pos hb_gt]
  · rcases lt_trichotomy (Real.log N₁ - Real.log N₂) 0 with hdz | hdz | hdz
    · have hma : a * (Real.log N₁ - Real.log N₂) ≤ α_star * (Real.log N₁ - Real.log N₂) :=
        mul_le_mul_of_nonpos_right ha hdz.le
      have hmb : b * (Real.log N₁ - Real.log N₂) ≤ α_star * (Real.log N₁ - Real.log N₂) :=
        mul_le_mul_of_nonpos_right hb hdz.le
      have ha_gt : Z_alpha W₁ N₁ a > Z_alpha W₂ N₂ a := (h_gt_iff a).mpr (by linarith)
      have hb_gt : Z_alpha W₁ N₁ b > Z_alpha W₂ N₂ b := (h_gt_iff b).mpr (by linarith)
      unfold pairConc; rw [if_pos ha_gt, if_pos hb_gt]
    · have hlog_pos : 0 < Real.log W₁ - Real.log W₂ := by
        rw [hdz, mul_zero] at hstar_lin; exact hstar_lin
      have ha_gt : Z_alpha W₁ N₁ a > Z_alpha W₂ N₂ a := (h_gt_iff a).mpr (by rw [hdz, mul_zero]; exact hlog_pos)
      have hb_gt : Z_alpha W₁ N₁ b > Z_alpha W₂ N₂ b := (h_gt_iff b).mpr (by rw [hdz, mul_zero]; exact hlog_pos)
      unfold pairConc; rw [if_pos ha_gt, if_pos hb_gt]
    · refine hpair_le ?_ ?_
      · intro hb_gt
        have hb_lin := (h_gt_iff b).mp hb_gt
        have hmul : a * (Real.log N₁ - Real.log N₂) ≤ b * (Real.log N₁ - Real.log N₂) :=
          mul_le_mul_of_nonneg_right hab hdz.le
        exact (h_gt_iff a).mpr (by linarith)
      · intro hb_ge
        rcases eq_or_lt_of_le hb_ge with hb_eq | hb_gt
        · have hb_lin := (h_eq_iff b).mp hb_eq.symm
          have hab_mul : a * (Real.log N₁ - Real.log N₂) ≤ b * (Real.log N₁ - Real.log N₂) :=
            mul_le_mul_of_nonneg_right hab hdz.le
          rcases eq_or_lt_of_le hab_mul with heq | hlt
          · exact ((h_eq_iff a).mpr (by linarith)).symm.le
          · exact ((h_gt_iff a).mpr (by linarith)).le
        · have hb_lin := (h_gt_iff b).mp hb_gt
          have hmul : a * (Real.log N₁ - Real.log N₂) ≤ b * (Real.log N₁ - Real.log N₂) :=
            mul_le_mul_of_nonneg_right hab hdz.le
          exact ((h_gt_iff a).mpr (by linarith)).le

/-- Sec. 3.2 (`sec:target`): for any binary target `y` separated by `Z_{α*}` on positive
careers `(W_i, N_i)`, the Mann-Whitney AUC / concordance score is unimodal around `α*`
(monotonically non-decreasing on `(-∞, α*]` and non-increasing on `[α*, ∞)`), and is
maximized on `[0, 1]` at the clipped exponent `max 0 (min 1 α*)`. -/
theorem prop_target_concordance_unimodal_clipped_max {ι : Type*} (s : Finset ι)
    (W N : ι → ℝ) (y : ι → Bool) (α_star : ℝ)
    (hW : ∀ i ∈ s, 0 < W i) (hN : ∀ i ∈ s, 0 < N i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, y i = true → y j = false →
      Z_alpha (W i) (N i) α_star > Z_alpha (W j) (N j) α_star) :
    let conc : ℝ → ℝ := fun α =>
      ∑ i ∈ s with y i = true, ∑ j ∈ s with y j = false, pairConc (W i) (N i) (W j) (N j) α
    MonotoneOn conc (Iic α_star) ∧
    AntitoneOn conc (Ici α_star) ∧
    (∀ α : ℝ, conc α ≤ conc α_star) ∧
    (let α_clip := max (0 : ℝ) (min (1 : ℝ) α_star)
     α_clip ∈ Icc (0 : ℝ) 1 ∧ ∀ α ∈ Icc (0 : ℝ) 1, conc α ≤ conc α_clip) := by
  intro conc
  have hmono : MonotoneOn conc (Iic α_star) := by
    intro a ha b hb hab
    dsimp [conc]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_filter] at hi hj
    exact (pairConc_unimodal_of_star (hW i hi.1) (hN i hi.1) (hW j hj.1) (hN j hj.1)
      (hsep i hi.1 j hj.1 hi.2 hj.2)).1 ha hb hab
  have hanti : AntitoneOn conc (Ici α_star) := by
    intro a ha b hb hab
    dsimp [conc]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_filter] at hi hj
    exact (pairConc_unimodal_of_star (hW i hi.1) (hN i hi.1) (hW j hj.1) (hN j hj.1)
      (hsep i hi.1 j hj.1 hi.2 hj.2)).2.1 ha hb hab
  have hmax : ∀ α : ℝ, conc α ≤ conc α_star := by
    intro α
    rcases le_total α α_star with hle | hge
    · exact hmono hle Set.right_mem_Iic hle
    · exact hanti Set.left_mem_Ici hge hge
  refine ⟨hmono, hanti, hmax, ?_⟩
  intro α_clip
  have hclip_mem : α_clip ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨hclip_mem, fun α hα => ?_⟩
  rcases le_total α_star 0 with hle0 | hge0
  · have hclip0 : α_clip = 0 := by
      dsimp [α_clip]
      rw [min_eq_right (by linarith), max_eq_left hle0]
    rw [hclip0]
    exact hanti hle0 (hle0.trans hα.1) hα.1
  · rcases le_total α_star 1 with hle1 | hge1
    · have hclip_star : α_clip = α_star := by
        dsimp [α_clip]
        rw [min_eq_right hle1, max_eq_right hge0]
      rw [hclip_star]
      exact hmax α
    · have hclip1 : α_clip = 1 := by
        dsimp [α_clip]
        rw [min_eq_left hge1]
        norm_num
      rw [hclip1]
      exact hmono (hα.2.trans hge1) hge1 hα.2

end TargetConcordance

section NoiseAndOLSAdditions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Sec. 3.3 (`sec:zstat`): persistent positive covariance (`Cov ≥ c₀ > 0` for `i ≠ j`) with
`SD(W) = c n^α` for any proportionality constant `c > 0` forces `α > 1/2` once
`1 + (c² - σ²)/c₀ < n`. -/
theorem prop_frequentist_pos_cov_sd_general_const {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Ω → ℝ)
    {c c₀ σ α : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀)
    (hlarge : 1 + (c ^ 2 - σ ^ 2) / c₀ < (n : ℝ))
    (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (hcov : ∀ i j, i ≠ j → c₀ ≤ cov[w i, w j; μ])
    (hsd : Real.sqrt (variance (fun ω => ∑ i, w i ω) μ) = c * (n : ℝ) ^ α) :
    1 / 2 < α := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hvar_ge := (prop_frequentist_pos_cov_var_gt hn w hc₀ hL2 hvar hcov).1
  have hvar_eq : variance (fun ω => ∑ i, w i ω) μ = c ^ 2 * (n : ℝ) ^ (2 * α) := by
    have hsq := congrArg (· ^ 2) hsd
    dsimp only at hsq
    rw [Real.sq_sqrt (variance_nonneg _ _), mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2,
        ← Real.rpow_mul hn_pos.le] at hsq
    rw [show α * ((2 : ℕ) : ℝ) = 2 * α by ring] at hsq
    exact hsq
  have hgt_c : c ^ 2 * (n : ℝ) < (n : ℝ) * σ ^ 2 + (n : ℝ) * ((n : ℝ) - 1) * c₀ := by
    have h1 : (c ^ 2 - σ ^ 2) < ((n : ℝ) - 1) * c₀ := by
      have : (c ^ 2 - σ ^ 2) / c₀ < (n : ℝ) - 1 := by linarith
      exact (div_lt_iff₀ hc₀).mp this
    nlinarith [hn_pos]
  have hgt : c ^ 2 * (n : ℝ) < c ^ 2 * (n : ℝ) ^ (2 * α) := by
    linarith [hvar_ge, hvar_eq]
  rw [mul_lt_mul_iff_right₀ (sq_pos_of_pos hc)] at hgt
  conv_lhs at hgt => rw [← Real.rpow_one (n : ℝ)]
  have hexp := (Real.rpow_lt_rpow_left_iff hn1).mp hgt
  linarith

/-- Sec. 7 & App. H (`app:uncert`): absolute sampling standard deviation `σ N^(1/2 - α)` strictly
increases with exposure `N > 0` for `α < 1/2` (such as `α = 1/5`), whereas relative noise
`σ / (r √N)` strictly decreases with `N > 0` for `r > 0`. -/
theorem prop_frequentist_sd_strictMono_N {σ α : ℝ} (hσ : 0 < σ) (hα : α < 1 / 2) :
    StrictMonoOn (fun N : ℝ => σ * N ^ ((1 / 2 : ℝ) - α)) (Ioi 0) := by
  intro a ha b hb hab
  have hexp : 0 < (1 / 2 : ℝ) - α := sub_pos.mpr hα
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab hexp) hσ

theorem prop_frequentist_rel_sd_strictAnti_N {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    StrictAntiOn (fun N : ℝ => σ / (r * Real.sqrt N)) (Ioi 0) := by
  intro a ha b hb hab
  have hs_lt : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt (le_of_lt ha) hab
  exact div_lt_div_of_pos_left hσ (mul_pos hr (Real.sqrt_pos.mpr ha))
    (mul_lt_mul_of_pos_left hs_lt hr)

/-- Sec. 3.3 (`sec:zstat`): exact variance of the individual OLS residual
`e_j = W_j / √N_j - r̂ √N_j` in the no-intercept regression of `W_s/√N_s` on `√N_s`
equals `(1 - N_j / N_tot) σ²` (so individual OLS residuals depend on `N_j / N_tot`
even though the errors `W_j/√N_j - r √N_j` are homoscedastic and `E[RSS] = (m-1)σ²`). -/
theorem ols_residual_var {m : ℕ} (W : Fin m → Ω → ℝ) (N : Fin m → ℝ) {σ : ℝ}
    (hN : ∀ j, 0 < N j)
    (hL2 : ∀ j, MemLp (W j) 2 μ)
    (hvar : ∀ j, variance (W j) μ = N j * σ ^ 2)
    (huncorr : ∀ j k, j ≠ k → cov[W j, W k; μ] = 0) (j : Fin m) :
    let N_tot : ℝ := ∑ i : Fin m, N i
    variance (fun ω => W j ω / Real.sqrt (N j) -
      ((∑ i : Fin m, W i ω) / N_tot) * Real.sqrt (N j)) μ =
      (1 - N j / N_tot) * σ ^ 2 := by
  intro N_tot
  have hN_tot_pos : 0 < N_tot :=
    Finset.sum_pos (fun i _ => hN i) ⟨j, Finset.mem_univ j⟩
  have hsNj : 0 < Real.sqrt (N j) := Real.sqrt_pos.mpr (hN j)
  have hsqNj : Real.sqrt (N j) ^ 2 = N j := Real.sq_sqrt (hN j).le
  let a : Fin m → ℝ := fun i =>
    if i = j then (1 : ℝ) / Real.sqrt (N j) - Real.sqrt (N j) / N_tot
    else -(Real.sqrt (N j) / N_tot)
  have heq : (fun ω => W j ω / Real.sqrt (N j) -
      ((∑ i : Fin m, W i ω) / N_tot) * Real.sqrt (N j)) =
      fun ω => ∑ i : Fin m, a i * W i ω := by
    ext ω
    have hsplit : ∑ i : Fin m, a i * W i ω =
        (W j ω / Real.sqrt (N j)) + ∑ i : Fin m, -(Real.sqrt (N j) / N_tot) * W i ω := by
      have hterm : ∀ i : Fin m,
          a i * W i ω = (if i = j then W j ω / Real.sqrt (N j) else 0) +
            (-(Real.sqrt (N j) / N_tot) * W i ω) := by
        intro i
        dsimp [a]
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [hsplit, ← Finset.mul_sum]
    ring
  rw [heq, variance_fun_sum (fun i => (hL2 i).const_mul (a i))]
  have hcov_term : ∀ i : Fin m,
      ∑ k : Fin m, cov[fun ω => a i * W i ω, fun ω => a k * W k ω; μ] =
        (a i) ^ 2 * N i * σ ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [covariance_self ((hL2 i).const_mul (a i)).aemeasurable, variance_const_mul, hvar i]
      ring
    · intro k _ hki
      rw [covariance_const_mul_left, covariance_const_mul_right, huncorr i k hki.symm,
          mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hcov_term]
  have hsum_coeff : ∑ i : Fin m, (a i) ^ 2 * N i = 1 - N j / N_tot := by
    rw [← Finset.add_sum_erase Finset.univ (fun i => (a i) ^ 2 * N i) (Finset.mem_univ j)]
    have haj : (a j) ^ 2 * N j = (1 - N j / N_tot) ^ 2 := by
      dsimp [a]
      rw [if_pos rfl]
      calc ((1 : ℝ) / Real.sqrt (N j) - Real.sqrt (N j) / N_tot) ^ 2 * N j
          = ((1 / Real.sqrt (N j) ^ 2 - 2 / N_tot + Real.sqrt (N j) ^ 2 / N_tot ^ 2) * N j) := by
              field_simp [hsNj.ne', hN_tot_pos.ne']
              ring
        _ = (1 / N j - 2 / N_tot + N j / N_tot ^ 2) * N j := by rw [hsqNj]
        _ = (1 - N j / N_tot) ^ 2 := by field_simp [(hN j).ne', hN_tot_pos.ne']; ring
    have ha_other : ∑ i ∈ Finset.univ.erase j, (a i) ^ 2 * N i =
        (N j / N_tot ^ 2) * (N_tot - N j) := by
      have hterm : ∀ i ∈ Finset.univ.erase j, (a i) ^ 2 * N i = (N j / N_tot ^ 2) * N i := by
        intro i hi
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        dsimp [a]
        rw [if_neg hne, neg_sq, div_pow, hsqNj]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_erase : ∑ i ∈ Finset.univ.erase j, N i = N_tot - N j := by
        have := Finset.add_sum_erase Finset.univ N (Finset.mem_univ j)
        dsimp only [N_tot]
        linarith
      rw [hsum_erase]
    rw [haj, ha_other]
    field_simp [hN_tot_pos.ne']
    ring
  rw [← Finset.sum_mul, hsum_coeff]

end NoiseAndOLSAdditions

/-- Sec. 3.5 (`sec:twoway_theory`): for non-negative coordinates and `α ∈ [0, 1)`, `Z_{α,2D}`
is the `ℓ_γ` norm `((Z₁)^γ + (Z₂)^γ)^(1/γ)` (in particular `ℓ_{5/4}` at `α = 1/5`). -/
theorem Z_twoway_both_nonneg {W₁ N₁ W₂ N₂ α : ℝ}
    (h1 : 0 ≤ W₁) (h2 : 0 ≤ W₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hα : α < 1) :
    Z_twoway W₁ N₁ W₂ N₂ α =
      (Z_alpha W₁ N₁ α ^ gamma α + Z_alpha W₂ N₂ α ^ gamma α) ^ (1 / gamma α) := by
  simpa [Fin.sum_univ_two] using twoway_nonneg_eq_radon h1 h2 hN₁ hN₂ hα

theorem Z_twoway_fifth_both_nonneg {W₁ N₁ W₂ N₂ : ℝ}
    (h1 : 0 ≤ W₁) (h2 : 0 ≤ W₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    Z_twoway W₁ N₁ W₂ N₂ (1 / 5) =
      (Z_alpha W₁ N₁ (1 / 5) ^ ((5 : ℝ) / 4) +
        Z_alpha W₂ N₂ (1 / 5) ^ ((5 : ℝ) / 4)) ^ ((4 : ℝ) / 5) := by
  have hg : gamma (1 / 5 : ℝ) = 5 / 4 := by unfold gamma; norm_num
  have h1g : (1 : ℝ) / gamma (1 / 5 : ℝ) = 4 / 5 := by rw [hg]; norm_num
  rw [Z_twoway_both_nonneg h1 h2 hN₁ hN₂ (by norm_num), hg]
  norm_num

/-- Sec. 6 & App. H (`app:uncert`): on the non-negative orthant (`W₁, W₂ ≥ 0` and
`W₁ + δ₁, W₂ + δ₂ ≥ 0`) with `α ∈ [0, 1)`, `Z_{α,2D}` satisfies the `ℓ_γ` triangle /
Lipschitz rounding bound `|ΔZ_{α,2D}| ≤ (|δ₁/N₁^α|^γ + |δ₂/N₂^α|^γ)^(1/γ) ≤ |δ₁|/N₁^α + |δ₂|/N₂^α`. -/
private lemma minkowski_two_nonneg {a₁ a₂ b₁ b₂ p : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hp : 1 ≤ p) :
    ((a₁ + b₁) ^ p + (a₂ + b₂) ^ p) ^ (1 / p) ≤
      (a₁ ^ p + a₂ ^ p) ^ (1 / p) + (b₁ ^ p + b₂ ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  set A : ℝ := (a₁ ^ p + a₂ ^ p) ^ (1 / p)
  set B : ℝ := (b₁ ^ p + b₂ ^ p) ^ (1 / p)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hAp : A ^ p = a₁ ^ p + a₂ ^ p := by
    dsimp [A]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hBp : B ^ p = b₁ ^ p + b₂ ^ p := by
    dsimp [B]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hAp0 : a₁ ^ p + a₂ ^ p = 0 := by rw [← hAp, ← hA0, Real.zero_rpow hp_pos.ne']
    have ha1_0 : a₁ ^ p = 0 := by linarith [Real.rpow_nonneg ha₁ p, Real.rpow_nonneg ha₂ p]
    have ha2_0 : a₂ ^ p = 0 := by linarith [Real.rpow_nonneg ha₁ p, Real.rpow_nonneg ha₂ p]
    have ha1z : a₁ = 0 := (Real.rpow_eq_zero_iff_of_nonneg ha₁).mp ha1_0 |>.1
    have ha2z : a₂ = 0 := (Real.rpow_eq_zero_iff_of_nonneg ha₂).mp ha2_0 |>.1
    simp [ha1z, ha2z, ← hA0, B]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hBp0 : b₁ ^ p + b₂ ^ p = 0 := by rw [← hBp, ← hB0, Real.zero_rpow hp_pos.ne']
      have hb1_0 : b₁ ^ p = 0 := by linarith [Real.rpow_nonneg hb₁ p, Real.rpow_nonneg hb₂ p]
      have hb2_0 : b₂ ^ p = 0 := by linarith [Real.rpow_nonneg hb₁ p, Real.rpow_nonneg hb₂ p]
      have hb1z : b₁ = 0 := (Real.rpow_eq_zero_iff_of_nonneg hb₁).mp hb1_0 |>.1
      have hb2z : b₂ = 0 := (Real.rpow_eq_zero_iff_of_nonneg hb₂).mp hb2_0 |>.1
      simp [hb1z, hb2z, ← hB0, A]
    · have hS : 0 < A + B := add_pos hA_pos hB_pos
      have hconv := convexOn_rpow hp
      have hcoord : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
          ((u + v) / (A + B)) ^ p ≤ (A / (A + B)) * (u / A) ^ p + (B / (A + B)) * (v / B) ^ p := by
        intro u v hu hv
        have heq : (u + v) / (A + B) = (A / (A + B)) • (u / A) + (B / (A + B)) • (v / B) := by
          rw [smul_eq_mul, smul_eq_mul]
          field_simp [hA_pos.ne', hB_pos.ne', hS.ne']
        rw [heq]
        exact hconv.2 (show u / A ∈ Ici (0 : ℝ) from div_nonneg hu hA_pos.le)
          (show v / B ∈ Ici (0 : ℝ) from div_nonneg hv hB_pos.le)
          (div_nonneg hA_pos.le hS.le) (div_nonneg hB_pos.le hS.le)
          (by field_simp [hS.ne'])
      have hc1 := hcoord a₁ b₁ ha₁ hb₁
      have hc2 := hcoord a₂ b₂ ha₂ hb₂
      have hsum_le : ((a₁ + b₁) / (A + B)) ^ p + ((a₂ + b₂) / (A + B)) ^ p ≤ 1 := by
        calc ((a₁ + b₁) / (A + B)) ^ p + ((a₂ + b₂) / (A + B)) ^ p
            ≤ ((A / (A + B)) * (a₁ / A) ^ p + (B / (A + B)) * (b₁ / B) ^ p) +
              ((A / (A + B)) * (a₂ / A) ^ p + (B / (A + B)) * (b₂ / B) ^ p) := add_le_add hc1 hc2
          _ = (A / (A + B)) * ((a₁ / A) ^ p + (a₂ / A) ^ p) +
              (B / (A + B)) * ((b₁ / B) ^ p + (b₂ / B) ^ p) := by ring
          _ = (A / (A + B)) * ((a₁ ^ p + a₂ ^ p) / A ^ p) +
              (B / (A + B)) * ((b₁ ^ p + b₂ ^ p) / B ^ p) := by
                rw [Real.div_rpow ha₁ hA_pos.le, Real.div_rpow ha₂ hA_pos.le,
                    Real.div_rpow hb₁ hB_pos.le, Real.div_rpow hb₂ hB_pos.le]
                ring
          _ = (A / (A + B)) * 1 + (B / (A + B)) * 1 := by
                rw [← hAp, div_self (Real.rpow_pos_of_pos hA_pos p).ne',
                    ← hBp, div_self (Real.rpow_pos_of_pos hB_pos p).ne']
          _ = 1 := by field_simp [hS.ne']
      rw [Real.div_rpow (add_nonneg ha₁ hb₁) hS.le, Real.div_rpow (add_nonneg ha₂ hb₂) hS.le,
          ← add_div, div_le_one (Real.rpow_pos_of_pos hS p)] at hsum_le
      have hrpow := Real.rpow_le_rpow (by positivity) hsum_le (one_div_pos.mpr hp_pos).le
      rwa [← Real.rpow_mul hS.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow

theorem app_h_twoway_rounding_bound {W₁ δ₁ N₁ W₂ δ₂ N₂ α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) (hW₁' : 0 ≤ W₁ + δ₁) (hW₂' : 0 ≤ W₂ + δ₂) :
    |Z_twoway (W₁ + δ₁) N₁ (W₂ + δ₂) N₂ α - Z_twoway W₁ N₁ W₂ N₂ α| ≤
      ((|δ₁| / N₁ ^ α) ^ gamma α + (|δ₂| / N₂ ^ α) ^ gamma α) ^ (1 / gamma α) ∧
    ((|δ₁| / N₁ ^ α) ^ gamma α + (|δ₂| / N₂ ^ α) ^ gamma α) ^ (1 / gamma α) ≤
      |δ₁| / N₁ ^ α + |δ₂| / N₂ ^ α := by
  have hg_ge : 1 ≤ gamma α := one_le_gamma h0 h1
  have hg_pos : 0 < gamma α := by linarith
  have hZ1_nn : 0 ≤ Z_alpha W₁ N₁ α := by unfold Z_alpha; positivity
  have hZ2_nn : 0 ≤ Z_alpha W₂ N₂ α := by unfold Z_alpha; positivity
  have hZ1'_nn : 0 ≤ Z_alpha (W₁ + δ₁) N₁ α := by unfold Z_alpha; positivity
  have hZ2'_nn : 0 ≤ Z_alpha (W₂ + δ₂) N₂ α := by unfold Z_alpha; positivity
  set d₁ : ℝ := |δ₁| / N₁ ^ α
  set d₂ : ℝ := |δ₂| / N₂ ^ α
  have hd1_nn : 0 ≤ d₁ := by positivity
  have hd2_nn : 0 ≤ d₂ := by positivity
  have h1_upper : Z_alpha (W₁ + δ₁) N₁ α ≤ Z_alpha W₁ N₁ α + d₁ := by
    unfold Z_alpha; dsimp [d₁]
    rw [add_div, add_le_add_iff_left]
    exact div_le_div_of_nonneg_right (le_abs_self δ₁) (Real.rpow_pos_of_pos hN₁ α).le
  have h2_upper : Z_alpha (W₂ + δ₂) N₂ α ≤ Z_alpha W₂ N₂ α + d₂ := by
    unfold Z_alpha; dsimp [d₂]
    rw [add_div, add_le_add_iff_left]
    exact div_le_div_of_nonneg_right (le_abs_self δ₂) (Real.rpow_pos_of_pos hN₂ α).le
  have h1_lower : Z_alpha W₁ N₁ α ≤ Z_alpha (W₁ + δ₁) N₁ α + d₁ := by
    unfold Z_alpha; dsimp [d₁]
    rw [add_div, add_assoc, le_add_iff_nonneg_right]
    have : 0 ≤ δ₁ / N₁ ^ α + |δ₁| / N₁ ^ α := by
      rw [← add_div]
      exact div_nonneg (by linarith [neg_abs_le δ₁]) (Real.rpow_pos_of_pos hN₁ α).le
    exact this
  have h2_lower : Z_alpha W₂ N₂ α ≤ Z_alpha (W₂ + δ₂) N₂ α + d₂ := by
    unfold Z_alpha; dsimp [d₂]
    rw [add_div, add_assoc, le_add_iff_nonneg_right]
    have : 0 ≤ δ₂ / N₂ ^ α + |δ₂| / N₂ ^ α := by
      rw [← add_div]
      exact div_nonneg (by linarith [neg_abs_le δ₂]) (Real.rpow_pos_of_pos hN₂ α).le
    exact this
  rw [Z_twoway_both_nonneg hW₁' hW₂' hN₁ hN₂ h1, Z_twoway_both_nonneg hW₁ hW₂ hN₁ hN₂ h1]
  have h_up : (Z_alpha (W₁ + δ₁) N₁ α ^ gamma α + Z_alpha (W₂ + δ₂) N₂ α ^ gamma α) ^ (1 / gamma α) -
      (Z_alpha W₁ N₁ α ^ gamma α + Z_alpha W₂ N₂ α ^ gamma α) ^ (1 / gamma α) ≤
      (d₁ ^ gamma α + d₂ ^ gamma α) ^ (1 / gamma α) := by
    have hm1 : (Z_alpha (W₁ + δ₁) N₁ α ^ gamma α + Z_alpha (W₂ + δ₂) N₂ α ^ gamma α) ^ (1 / gamma α) ≤
        ((Z_alpha W₁ N₁ α + d₁) ^ gamma α + (Z_alpha W₂ N₂ α + d₂) ^ gamma α) ^ (1 / gamma α) := by
      refine Real.rpow_le_rpow (by positivity) (add_le_add
        (Real.rpow_le_rpow hZ1'_nn h1_upper hg_pos.le)
        (Real.rpow_le_rpow hZ2'_nn h2_upper hg_pos.le)) (one_div_pos.mpr hg_pos).le
    linarith [minkowski_two_nonneg hZ1_nn hZ2_nn hd1_nn hd2_nn hg_ge]
  have h_dn : (Z_alpha W₁ N₁ α ^ gamma α + Z_alpha W₂ N₂ α ^ gamma α) ^ (1 / gamma α) -
      (Z_alpha (W₁ + δ₁) N₁ α ^ gamma α + Z_alpha (W₂ + δ₂) N₂ α ^ gamma α) ^ (1 / gamma α) ≤
      (d₁ ^ gamma α + d₂ ^ gamma α) ^ (1 / gamma α) := by
    have hm1 : (Z_alpha W₁ N₁ α ^ gamma α + Z_alpha W₂ N₂ α ^ gamma α) ^ (1 / gamma α) ≤
        ((Z_alpha (W₁ + δ₁) N₁ α + d₁) ^ gamma α + (Z_alpha (W₂ + δ₂) N₂ α + d₂) ^ gamma α) ^ (1 / gamma α) := by
      refine Real.rpow_le_rpow (by positivity) (add_le_add
        (Real.rpow_le_rpow hZ1_nn h1_lower hg_pos.le)
        (Real.rpow_le_rpow hZ2_nn h2_lower hg_pos.le)) (one_div_pos.mpr hg_pos).le
    linarith [minkowski_two_nonneg hZ1'_nn hZ2'_nn hd1_nn hd2_nn hg_ge]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hsuper : d₁ ^ gamma α + d₂ ^ gamma α ≤ (d₁ + d₂) ^ gamma α :=
    Real.add_rpow_le_rpow_add hd1_nn hd2_nn hg_ge
  have hrpow := Real.rpow_le_rpow (by positivity) hsuper (one_div_pos.mpr hg_pos).le
  rwa [← Real.rpow_mul (add_nonneg hd1_nn hd2_nn), mul_one_div_cancel hg_pos.ne', Real.rpow_one] at hrpow

/-- App. B (`app:twoway`): for `α ∈ (0, 1/2]` and `W_pitch ≠ 0` (and symmetrically `W_pos ≠ 0`),
`Z_{α,2D}` is not twice Fréchet differentiable on `ℝ²` at `W_k = 0`. -/
theorem Z_twoway_not_twice_fderiv_at_W1_zero {PA W_pitch BF α : ℝ}
    (h0 : 0 < α) (hhalf : α ≤ 1 / 2) (hPA : 0 < PA) (hBF : 0 < BF) (hW₂ : W_pitch ≠ 0) :
    ¬ DifferentiableAt ℝ (fderiv ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α)) (0, W_pitch) := by
  intro hdiff
  have hnot := (Z_twoway_not_twice_diff_at_W1_zero h0 hhalf hPA hBF hW₂).1
  apply hnot
  have h1 : α < 1 := by linarith
  have hI0 : I_twoway 0 PA W_pitch BF α ≠ 0 := by
    unfold I_twoway signedPow
    rw [Real.sign_zero, zero_mul, zero_div, zero_add]
    have hBFpow : BF ^ (gamma α - 1) ≠ 0 := (Real.rpow_pos_of_pos hBF _).ne'
    have hs : Real.sign W_pitch ≠ 0 := by
      rcases lt_or_gt_of_ne hW₂ with hneg | hpos
      · rw [Real.sign_of_neg hneg]; norm_num
      · rw [Real.sign_of_pos hpos]; norm_num
    exact div_ne_zero (mul_ne_zero hs (Real.rpow_pos_of_pos (abs_pos.mpr hW₂) _).ne') hBFpow
  have hI_cont : Continuous (fun w : ℝ => I_twoway w PA W_pitch BF α) := by
    unfold I_twoway
    exact ((signedPow_continuous (gamma_pos h1)).div_const _).add continuous_const
  have hev_I_ne : ∀ᶠ w in 𝓝 (0 : ℝ), I_twoway w PA W_pitch BF α ≠ 0 :=
    hI_cont.continuousAt.eventually_ne hI0
  have hev_deriv : (deriv (fun w => Z_twoway w PA W_pitch BF α)) =ᶠ[𝓝 (0 : ℝ)]
      fun w => fderiv ℝ (fun p : ℝ × ℝ => Z_twoway p.1 PA p.2 BF α) (w, W_pitch) (1, 0) := by
    filter_upwards [hev_I_ne] with w hw
    have hfd := Z_twoway_hasFDerivAt h0 h1 hPA hBF hw
    have hpd := Z_twoway_hasDerivAt_W1 h0 h1 hPA hw
    rw [hpd.deriv, hfd.fderiv]
    simp
  have hcomp : DifferentiableAt ℝ
      (fun w : ℝ => fderiv ℝ (fun p : ℝ × ℝ => Z_twoway p.1 PA p.2 BF α) (w, W_pitch) (1, 0)) 0 := by
    have hinj : DifferentiableAt ℝ (fun w : ℝ => (w, W_pitch)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const W_pitch)
    exact (hdiff.comp 0 hinj).clm_apply (differentiableAt_const (1, 0))
  exact hcomp.congr_of_eventuallyEq hev_deriv

theorem Z_twoway_not_twice_fderiv_at_W2_zero {W_pos PA BF α : ℝ}
    (h0 : 0 < α) (hhalf : α ≤ 1 / 2) (hPA : 0 < PA) (hBF : 0 < BF) (hW₁ : W_pos ≠ 0) :
    ¬ DifferentiableAt ℝ (fderiv ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α)) (W_pos, 0) := by
  intro hdiff
  have hnot := (Z_twoway_not_twice_diff_at_W2_zero h0 hhalf hPA hBF hW₁).1
  apply hnot
  have h1 : α < 1 := by linarith
  have hI0 : I_twoway W_pos PA 0 BF α ≠ 0 := by
    unfold I_twoway signedPow
    rw [Real.sign_zero, zero_mul, zero_div, add_zero]
    have hPApow : PA ^ (gamma α - 1) ≠ 0 := (Real.rpow_pos_of_pos hPA _).ne'
    have hs : Real.sign W_pos ≠ 0 := by
      rcases lt_or_gt_of_ne hW₁ with hneg | hpos
      · rw [Real.sign_of_neg hneg]; norm_num
      · rw [Real.sign_of_pos hpos]; norm_num
    exact div_ne_zero (mul_ne_zero hs (Real.rpow_pos_of_pos (abs_pos.mpr hW₁) _).ne') hPApow
  have hI_cont : Continuous (fun w : ℝ => I_twoway W_pos PA w BF α) := by
    unfold I_twoway
    exact continuous_const.add ((signedPow_continuous (gamma_pos h1)).div_const _)
  have hev_I_ne : ∀ᶠ w in 𝓝 (0 : ℝ), I_twoway W_pos PA w BF α ≠ 0 :=
    hI_cont.continuousAt.eventually_ne hI0
  have hev_deriv : (deriv (fun w => Z_twoway W_pos PA w BF α)) =ᶠ[𝓝 (0 : ℝ)]
      fun w => fderiv ℝ (fun p : ℝ × ℝ => Z_twoway p.1 PA p.2 BF α) (W_pos, w) (0, 1) := by
    filter_upwards [hev_I_ne] with w hw
    have hfd := Z_twoway_hasFDerivAt h0 h1 hPA hBF hw
    have hpd := Z_twoway_hasDerivAt_W2 h0 h1 hBF hw
    rw [hpd.deriv, hfd.fderiv]
    simp
  have hcomp : DifferentiableAt ℝ
      (fun w : ℝ => fderiv ℝ (fun p : ℝ × ℝ => Z_twoway p.1 PA p.2 BF α) (W_pos, w) (0, 1)) 0 := by
    have hinj : DifferentiableAt ℝ (fun w : ℝ => (W_pos, w)) 0 :=
      (differentiableAt_const W_pos).prodMk differentiableAt_id
    exact (hdiff.comp 0 hinj).clm_apply (differentiableAt_const (0, 1))
  exact hcomp.congr_of_eventuallyEq hev_deriv

/-- App. B (`app:twoway`): strict anti-monotonicity of `Z_{α,2D}` in positive secondary exposure `N₂`. -/
theorem Z_twoway_pos_strictAnti_exposure {W₁ N₁ W₂ N₂ N₂' α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hW₂ : 0 < W₂) (hN₂ : 0 < N₂) (hNlt : N₂ < N₂') :
    Z_twoway W₁ N₁ W₂ N₂' α < Z_twoway W₁ N₁ W₂ N₂ α := by
  have hg : 0 < gamma α := gamma_pos h1
  have hg_sub : 0 < gamma α - 1 := by linarith [one_lt_gamma h0 h1]
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  apply signedPow_strictMono hinv
  unfold I_twoway
  rw [add_lt_add_iff_left, signedPow_nonneg hW₂.le hg]
  have hnum : 0 < W₂ ^ gamma α := Real.rpow_pos_of_pos hW₂ _
  have hden1 : 0 < N₂ ^ (gamma α - 1) := Real.rpow_pos_of_pos hN₂ _
  have hden2 : N₂ ^ (gamma α - 1) < N₂' ^ (gamma α - 1) :=
    Real.rpow_lt_rpow hN₂.le hNlt hg_sub
  exact div_lt_div_of_pos_left hnum hden1 hden2

/-- App. B (`app:twoway`): one-sided normal tail probability is strictly smaller than the
corresponding two-sided `χ²_1` and `χ²_2` tail probabilities for every `t > 0`, so one-sided
normal calibration shrinks even more strictly (`z_cal_1s < √t_2s < √t`). -/
theorem chi2_one_sided_dominance_gaussian_strict (v : ℝ≥0) (hv : v ≠ 0) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    let μ := gaussianReal 0 v
    let μp : Measure (ℝ × ℝ) := μ.prod μ
    μ {z | Real.sqrt t * σ ≤ z} < μp {p | t ≤ p.1 ^ 2 / σ ^ 2} ∧
    μp {p | t ≤ p.1 ^ 2 / σ ^ 2} < μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} := by
  intro μ μp
  refine ⟨?_, chi2_dominance_gaussian_strict v hv hσ ht⟩
  let E_pos : Set (ℝ × ℝ) := {p | Real.sqrt t * σ ≤ p.1}
  let E_neg : Set (ℝ × ℝ) := {p | p.1 ≤ -(Real.sqrt t * σ)}
  let E_two : Set (ℝ × ℝ) := {p | t ≤ p.1 ^ 2 / σ ^ 2}
  have hpos_eq : E_pos = (Ici (Real.sqrt t * σ)) ×ˢ Set.univ := by
    ext p; simp [E_pos]
  have hμ_Epos : μp E_pos = μ {z | Real.sqrt t * σ ≤ z} := by
    rw [hpos_eq]
    dsimp [μp]
    rw [Measure.prod_prod, measure_univ, mul_one]
    rfl
  have hE_neg_meas : MeasurableSet E_neg :=
    measurableSet_le measurable_fst measurable_const
  have hdisj : Disjoint E_pos E_neg := by
    refine Set.disjoint_left.mpr fun p hp1 hp2 => ?_
    dsimp [E_pos, E_neg] at hp1 hp2
    have hgt : 0 < Real.sqrt t * σ := mul_pos (Real.sqrt_pos.mpr ht) hσ
    linarith [hp1, hp2]
  have hunion : E_pos ∪ E_neg = E_two := by
    ext p
    simp only [Set.mem_union, Set.mem_setOf_eq, E_pos, E_neg, E_two]
    have hsq_eq : t * σ ^ 2 = (Real.sqrt t * σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht.le]
    rw [le_div_iff₀ (sq_pos_of_pos hσ), hsq_eq, sq_le_sq, abs_of_pos (mul_pos (Real.sqrt_pos.mpr ht) hσ)]
    simpa [or_comm] using (le_abs' (a := Real.sqrt t * σ) (b := p.1)).symm
  have hvol_ac : volume ≪ μ := gaussianReal_absolutelyContinuous' 0 hv
  have hneg_pos : 0 < μp E_neg := by
    let a : ℝ := Real.sqrt t * σ
    let A : Set ℝ := Ioo (-(a + 1)) (-a)
    have hA_sub : A ×ˢ Set.univ ⊆ E_neg := by
      intro ⟨x, y⟩ ⟨hx, _⟩
      exact hx.2.le
    have hA_pos : 0 < μ A := by
      rw [pos_iff_ne_zero]
      intro h0
      have hv0 := hvol_ac h0
      have hvolA : volume A = ENNReal.ofReal (-a - -(a + 1)) := Real.volume_Ioo
      rw [hv0] at hvolA
      norm_num at hvolA
    have hprod_pos : 0 < μp (A ×ˢ Set.univ) := by
      dsimp [μp]
      rw [Measure.prod_prod, measure_univ, mul_one]
      exact hA_pos
    exact hprod_pos.trans_le (measure_mono hA_sub)
  change μ {z | Real.sqrt t * σ ≤ z} < μp E_two
  rw [← hμ_Epos, ← hunion, measure_union hdisj hE_neg_meas]
  exact ENNReal.lt_add_right (measure_ne_top μp E_pos) hneg_pos.ne'

theorem chi2_one_sided_calibration_shrinks (v : ℝ≥0) (hv : v ≠ 0) {σ t t_2s z_1s : ℝ}
    (hσ : 0 < σ) (ht : 0 < t)
    (hmatch_2s : (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t_2s ≤ p.1 ^ 2 / σ ^ 2} =
      (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2})
    (hmatch_1s : gaussianReal 0 v {z | z_1s * σ ≤ z} =
      (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}) :
    z_1s < Real.sqrt t ∧ (0 < t_2s → z_1s < Real.sqrt t_2s ∧ Real.sqrt t_2s < Real.sqrt t) := by
  let μ := gaussianReal 0 v
  let μp := μ.prod μ
  have hdom_t := chi2_one_sided_dominance_gaussian_strict v hv hσ ht
  have h1 : μ {z | Real.sqrt t * σ ≤ z} < μ {z | z_1s * σ ≤ z} := by
    rw [hmatch_1s]
    exact hdom_t.1.trans hdom_t.2
  have hz_lt_t : z_1s < Real.sqrt t := by
    by_contra hge
    have hle : Real.sqrt t * σ ≤ z_1s * σ := mul_le_mul_of_nonneg_right (not_lt.mp hge) hσ.le
    have hmono : μ {z | z_1s * σ ≤ z} ≤ μ {z | Real.sqrt t * σ ≤ z} :=
      measure_mono fun z hz => hle.trans hz
    exact h1.not_ge hmono
  refine ⟨hz_lt_t, fun ht2s => ?_⟩
  have h2s_lt : t_2s < t := chi2_calibration_shrinks v hv hσ ht hmatch_2s
  have hsqrt_2s : Real.sqrt t_2s < Real.sqrt t := Real.sqrt_lt_sqrt ht2s.le h2s_lt
  have hdom_2s := (chi2_one_sided_dominance_gaussian_strict v hv hσ ht2s).1
  have h2 : μ {z | Real.sqrt t_2s * σ ≤ z} < μ {z | z_1s * σ ≤ z} := by
    rw [hmatch_1s, ← hmatch_2s]
    exact hdom_2s
  have hz_lt_2s : z_1s < Real.sqrt t_2s := by
    by_contra hge
    have hle : Real.sqrt t_2s * σ ≤ z_1s * σ := mul_le_mul_of_nonneg_right (not_lt.mp hge) hσ.le
    have hmono : μ {z | z_1s * σ ≤ z} ≤ μ {z | Real.sqrt t_2s * σ ≤ z} :=
      measure_mono fun z hz => hle.trans hz
    exact h2.not_ge hmono
  exact ⟨hz_lt_2s, hsqrt_2s⟩

private lemma lt_rpow_div_nat {a b : ℝ} (p q : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hlt : a ^ q < b ^ p) : a < b ^ ((p : ℝ) / q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr := Real.rpow_lt_rpow (pow_nonneg ha q) hlt (one_div_pos.mpr hq_pos)
  have h1 : (a ^ q) ^ (1 / (q : ℝ)) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have h2 : (b ^ p) ^ (1 / (q : ℝ)) = b ^ ((p : ℝ) / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_one_div]
  rwa [h1, h2] at hr

private lemma rpow_div_nat_lt {a b : ℝ} (p q : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hlt : a ^ p < b ^ q) : a ^ ((p : ℝ) / q) < b := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hr := Real.rpow_lt_rpow (pow_nonneg ha p) hlt (one_div_pos.mpr hq_pos)
  have h1 : (a ^ p) ^ (1 / (q : ℝ)) = a ^ ((p : ℝ) / q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div]
  have h2 : (b ^ q) ^ (1 / (q : ℝ)) = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  rwa [h1, h2] at hr

/-- Sec. 3.4 & 6.3-6.4: exact numerical brackets for `2^(γ(1/4)) = 2^(4/3) ≈ 2.5`,
`2^(1 - 1/5) = 2^0.8 ≈ 1.74` (+74%), `4^(1 - 1/5) = 4^0.8 ≈ 3.03` (≈ 3x),
and `(750/280)^0.2 ≈ 1.22`, `(750/2000)^0.2 ≈ 0.82`. -/
theorem paper_exponent_numerical_bounds :
    ((251 / 100 : ℝ) < (2 : ℝ) ^ gamma (1 / 4) ∧ (2 : ℝ) ^ gamma (1 / 4) < (253 / 100 : ℝ)) ∧
    ((174 / 100 : ℝ) < (2 : ℝ) ^ (1 - (1 / 5 : ℝ)) ∧ (2 : ℝ) ^ (1 - (1 / 5 : ℝ)) < (1745 / 1000 : ℝ)) ∧
    ((303 / 100 : ℝ) < (4 : ℝ) ^ (1 - (1 / 5 : ℝ)) ∧ (4 : ℝ) ^ (1 - (1 / 5 : ℝ)) < (304 / 100 : ℝ)) ∧
    ((1215 / 1000 : ℝ) < ((750 : ℝ) / 280) ^ (1 / 5 : ℝ) ∧ ((750 : ℝ) / 280) ^ (1 / 5 : ℝ) < (1225 / 1000 : ℝ)) ∧
    ((815 / 1000 : ℝ) < ((750 : ℝ) / 2000) ^ (1 / 5 : ℝ) ∧ ((750 : ℝ) / 2000) ^ (1 / 5 : ℝ) < (825 / 1000 : ℝ)) := by
  have hg4 : gamma (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by unfold gamma; norm_num
  have h15 : (1 : ℝ) - 1 / 5 = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have h15' : (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hg4]; exact lt_rpow_div_nat 4 3 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [hg4]; exact rpow_div_nat_lt 4 3 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15]; exact lt_rpow_div_nat 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15]; exact rpow_div_nat_lt 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15]; exact lt_rpow_div_nat 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15]; exact rpow_div_nat_lt 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15']; exact lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15']; exact rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15']; exact lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  · rw [h15']; exact rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)

/-! ### 15.13 Completeness Additions: Extension Scaling, Opportunity Cost, Two-Way Boost, Null Effective Exponent, and Appendix H Brackets -/

/-- Sec. 6.1 (`sec:hitters`): extending a career `(W, N)` by `ΔN` events at its career rate `W / N`
scales `Z_α` by `(1 + ΔN / N)^(1 - α)`. -/
theorem z_alpha_constant_rate_extension {W N ΔN α : ℝ} (hN : 0 < N) (hNΔ : 0 < N + ΔN) :
    Z_alpha (W + (W / N) * ΔN) (N + ΔN) α =
      (1 + ΔN / N) ^ (1 - α) * Z_alpha W N α := by
  have hc : 0 < 1 + ΔN / N := by
    rw [show (1 : ℝ) + ΔN / N = (N + ΔN) / N by rw [add_div, div_self hN.ne']]
    exact div_pos hNΔ hN
  have hW : W + (W / N) * ΔN = (1 + ΔN / N) * W := by ring
  have hN' : N + ΔN = (1 + ΔN / N) * N := by
    rw [add_mul, one_mul, div_mul_cancel₀ ΔN hN.ne']
  rw [hW, hN']
  exact z_alpha_homogeneous_scaling hc hN

/-- Sec. 6.1 (`sec:hitters`): for a positive exposure extension `ΔN > 0`, the constant-rate
scaling factor `(1 + ΔN / N)^(1 - α)` is strictly decreasing in `α`. -/
theorem z_alpha_constant_rate_extension_strictAnti_alpha {N ΔN : ℝ} (hN : 0 < N) (hΔN : 0 < ΔN) :
    StrictAnti (fun α : ℝ => (1 + ΔN / N) ^ (1 - α)) := by
  intro α₁ α₂ hα
  dsimp only
  have hbase : 1 < 1 + ΔN / N := by linarith [div_pos hΔN hN]
  exact Real.rpow_lt_rpow_of_exponent_lt hbase (by linarith)

/-- Sec. 3.4 & 4 (`sec:value`, `sec:gamma`): valuing seasons above a positive baseline `r_avg`
(`0 < r_avg < s₁ < s₂`) strictly increases the value ratio `(s₂ - r_avg)/(s₁ - r_avg) > s₂/s₁`
and implies an effective convexity exponent `γ_eff > 1`. -/
theorem lineup_opportunity_cost_ratio {s₁ s₂ r_avg : ℝ}
    (hravg : 0 < r_avg) (hs₁ : r_avg < s₁) (hs : s₁ < s₂) :
    let γ_eff := Real.log ((s₂ - r_avg) / (s₁ - r_avg)) / Real.log (s₂ / s₁)
    s₂ / s₁ < (s₂ - r_avg) / (s₁ - r_avg) ∧
      1 < γ_eff ∧
      (s₂ / s₁) ^ γ_eff = (s₂ - r_avg) / (s₁ - r_avg) := by
  intro γ_eff
  have hs₁_pos : 0 < s₁ := hravg.trans hs₁
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs
  have hsub₁_pos : 0 < s₁ - r_avg := sub_pos.mpr hs₁
  have hsub₂_pos : 0 < s₂ - r_avg := sub_pos.mpr (hs₁.trans hs)
  have hratio_gt : s₂ / s₁ < (s₂ - r_avg) / (s₁ - r_avg) := by
    rw [div_lt_div_iff₀ hs₁_pos hsub₁_pos]
    nlinarith [mul_pos hravg (sub_pos.mpr hs)]
  have hs_ratio_gt1 : 1 < s₂ / s₁ := (one_lt_div hs₁_pos).mpr hs
  have hlog_den : 0 < Real.log (s₂ / s₁) := Real.log_pos hs_ratio_gt1
  have hlog_lt : Real.log (s₂ / s₁) < Real.log ((s₂ - r_avg) / (s₁ - r_avg)) :=
    (Real.log_lt_log_iff (div_pos hs₂_pos hs₁_pos) (div_pos hsub₂_pos hsub₁_pos)).mpr hratio_gt
  have hγ_gt1 : 1 < γ_eff := (one_lt_div hlog_den).mpr hlog_lt
  have hpow : (s₂ / s₁) ^ γ_eff = (s₂ - r_avg) / (s₁ - r_avg) := by
    rw [← Real.log_injOn_pos.eq_iff
      (Real.rpow_pos_of_pos (div_pos hs₂_pos hs₁_pos) _) (div_pos hsub₂_pos hsub₁_pos)]
    rw [Real.log_rpow (div_pos hs₂_pos hs₁_pos)]
    dsimp [γ_eff]
    exact div_mul_cancel₀ _ hlog_den.ne'
  exact ⟨hratio_gt, hγ_gt1, hpow⟩

/-- Sec. 4 (`sec:gamma`, L351): relative to `2 WAR`, a `10-WAR` season is worth `8/3` (≈ `2.7`) of a
`5-WAR` season, giving `γ_eff = log₂(8/3) ∈ (1.4, 1.42)`. -/
theorem lineup_opportunity_cost_benchmark :
    ((10 : ℝ) - 2) / (5 - 2) = 8 / 3 ∧
      ((266 / 100 : ℝ) < (8 / 3 : ℝ) ∧ (8 / 3 : ℝ) < (267 / 100 : ℝ)) ∧
      (2 : ℝ) ^ (Real.log (8 / 3) / Real.log 2) = 8 / 3 ∧
      (7 / 5 : ℝ) < Real.log (8 / 3) / Real.log 2 ∧
      Real.log (8 / 3) / Real.log 2 < (17 / 12 : ℝ) := by
  have hratio : ((10 : ℝ) - 2) / (5 - 2) = 8 / 3 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ (Real.log (8 / 3) / Real.log 2) = 8 / 3 := by
    rw [← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num),
        Real.log_rpow (by norm_num)]
    exact div_mul_cancel₀ _ hlog2.ne'
  have hlow : (7 / 5 : ℝ) < Real.log (8 / 3) / Real.log 2 := by
    have h2pow : (2 : ℝ) ^ (((7 : ℕ) : ℝ) / (5 : ℕ)) < 8 / 3 :=
      rpow_div_nat_lt 7 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
    norm_num at h2pow
    have hlog := (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)).mpr h2pow
    rw [Real.log_rpow (by norm_num)] at hlog
    exact (lt_div_iff₀ hlog2).mpr hlog
  have hhigh : Real.log (8 / 3) / Real.log 2 < (17 / 12 : ℝ) := by
    have h2pow : (8 / 3 : ℝ) < (2 : ℝ) ^ (((17 : ℕ) : ℝ) / (12 : ℕ)) :=
      lt_rpow_div_nat 17 12 (by norm_num) (by norm_num) (by omega) (by norm_num)
    norm_num at h2pow
    have hlog := (Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).mpr h2pow
    rw [Real.log_rpow (by norm_num)] at hlog
    exact (div_lt_iff₀ hlog2).mpr hlog
  exact ⟨hratio, ⟨by norm_num, by norm_num⟩, hpow, hlow, hhigh⟩

/-- Sec. 4 (`sec:gamma`, Table 2): upper interval endpoint `γ ≤ 1.40` implies `α = 1 - 1/γ < 0.29`. -/
theorem paper_upper_gamma_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 140 / 100) :
    1 - 1 / γ < (29 / 100 : ℝ) := by
  have hinv : (100 / 140 : ℝ) ≤ 1 / γ := by
    rw [show (100 / 140 : ℝ) = 1 / (140 / 100 : ℝ) by norm_num]
    exact div_le_div_of_nonneg_left zero_le_one hγ0 hγ
  linarith

/-- Sec. 6.4 & App. B (`def:twoway`): the positive two-coordinate boost factor `(1 + ρ^γ)^(1/γ)`
is strictly increasing in the coordinate ratio `ρ ≥ 0`. -/
theorem twoway_pos_ratio_factor_strictMono {α : ℝ} (hα : α < 1) :
    StrictMonoOn (fun ρ : ℝ => (1 + ρ ^ gamma α) ^ (1 / gamma α)) (Ici 0) := by
  intro ρ₁ (hρ₁ : 0 ≤ ρ₁) ρ₂ _ hlt
  have hg : 0 < gamma α := gamma_pos hα
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  have hpow : ρ₁ ^ gamma α < ρ₂ ^ gamma α := Real.rpow_lt_rpow hρ₁ hlt hg
  have hadd : 1 + ρ₁ ^ gamma α < 1 + ρ₂ ^ gamma α := by linarith
  exact Real.rpow_lt_rpow (by positivity) hadd hinv

/-- Sec. 6.4 & App. B (`def:twoway`): for positive coordinates with `0 ≤ Z₂ ≤ Z₁`, the relative
two-way boost `(Z_{α,2D} - Z₁) / Z₁` lies in `[0, 2^(1 - α) - 1]`, vanishes iff `Z₂ = 0`, attains
`2^(1 - α) - 1` iff `Z₂ / Z₁ = 1`, and satisfies `0.74 < 2^0.8 - 1 < 0.75` and
`0.41 < √2 - 1 < 0.42`. -/
theorem twoway_pos_relative_boost_le {W₁ N₁ W₂ N₂ α : ℝ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hα : α < 1)
    (hZ₁ : 0 < Z_alpha W₁ N₁ α) (hZ₂ : 0 ≤ Z_alpha W₂ N₂ α)
    (hle : Z_alpha W₂ N₂ α ≤ Z_alpha W₁ N₁ α) :
    let Z₁ := Z_alpha W₁ N₁ α
    let Z₂ := Z_alpha W₂ N₂ α
    let boost := (Z_twoway W₁ N₁ W₂ N₂ α - Z₁) / Z₁
    0 ≤ boost ∧ (boost = 0 ↔ Z₂ = 0) ∧
      boost ≤ 2 ^ (1 - α) - 1 ∧ (boost = 2 ^ (1 - α) - 1 ↔ Z₂ / Z₁ = 1) ∧
      ((74 / 100 : ℝ) < (2 : ℝ) ^ (1 - (1 / 5 : ℝ)) - 1 ∧
        (2 : ℝ) ^ (1 - (1 / 5 : ℝ)) - 1 < (75 / 100 : ℝ)) ∧
      ((41 / 100 : ℝ) < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < (42 / 100 : ℝ)) := by
  intro Z₁ Z₂ boost
  obtain ⟨_, ⟨hge, heq0⟩, ⟨hle2, heq2⟩⟩ := twoway_pos_ratio_exact hN₁ hN₂ hα hZ₁ hZ₂ hle
  have hnn : 0 ≤ boost := div_nonneg (sub_nonneg.mpr hge) hZ₁.le
  have hzero_iff : boost = 0 ↔ Z₂ = 0 := by
    dsimp [boost]
    rw [div_eq_zero_iff, or_iff_left hZ₁.ne', sub_eq_zero]
    exact heq0
  have hsplit : boost = Z_twoway W₁ N₁ W₂ N₂ α / Z₁ - 1 := by
    dsimp [boost]
    rw [sub_div, div_self hZ₁.ne']
  have hle_max : boost ≤ 2 ^ (1 - α) - 1 := by
    rw [hsplit]
    linarith [(div_le_iff₀ hZ₁).mpr hle2]
  have hmax_iff : boost = 2 ^ (1 - α) - 1 ↔ Z₂ / Z₁ = 1 := by
    rw [hsplit]
    have h1 : Z_twoway W₁ N₁ W₂ N₂ α / Z₁ - 1 = 2 ^ (1 - α) - 1 ↔
        Z_twoway W₁ N₁ W₂ N₂ α = 2 ^ (1 - α) * Z₁ := by
      constructor <;> intro h
      · have hdiv : Z_twoway W₁ N₁ W₂ N₂ α / Z₁ = 2 ^ (1 - α) := by linarith
        exact (div_eq_iff hZ₁.ne').mp hdiv
      · have hdiv : Z_twoway W₁ N₁ W₂ N₂ α / Z₁ = 2 ^ (1 - α) := (div_eq_iff hZ₁.ne').mpr h
        linarith
    exact h1.trans heq2
  have h08 := paper_exponent_numerical_bounds.2.1
  have hsqrt_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((141 / 100 : ℝ) ^ 2) < 2)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hsqrt_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (142 / 100 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  exact ⟨hnn, hzero_iff, hle_max, hmax_iff,
    ⟨by linarith [h08.1], by linarith [h08.2]⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Sec. 6.4 (`sec:twoway_empirical`): the opposite-sign retention factor `(1 - ρ^γ)^(1/γ)`
is strictly decreasing in the negative ratio `ρ ∈ [0, 1]`. -/
theorem twoway_opp_sign_factor_strictAnti {α : ℝ} (hα : α < 1) :
    StrictAntiOn (fun ρ : ℝ => (1 - ρ ^ gamma α) ^ (1 / gamma α)) (Icc 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hg : 0 < gamma α := gamma_pos hα
  have hinv : 0 < 1 / gamma α := one_div_pos.mpr hg
  have hpow : ρ₁ ^ gamma α < ρ₂ ^ gamma α := Real.rpow_lt_rpow hρ₁.1 hlt hg
  have hsub : 1 - ρ₂ ^ gamma α < 1 - ρ₁ ^ gamma α := by linarith
  have hnn : 0 ≤ 1 - ρ₂ ^ gamma α := by
    have hle : ρ₂ ^ gamma α ≤ 1 := Real.rpow_le_one hρ₂.1 hρ₂.2 hg.le
    linarith
  exact Real.rpow_lt_rpow hnn hsub hinv

/-- Appendix C (`app:null`): for `α < 1`, `0 < D`, and `0 < W`, the effective exponent
`α_eff = α + (1 - α) λ D / W` is strictly increasing in the null multiplier `λ`. -/
theorem prop_null_lambda_alpha_eff_strictMono_lam {W D α : ℝ}
    (hα : α < 1) (hD : 0 < D) (hW : 0 < W) :
    StrictMono (fun lam : ℝ => α + (1 - α) * (lam * D / W)) := by
  intro a b hab
  dsimp only
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hDW : 0 < D / W := div_pos hD hW
  have hmul : a * (D / W) < b * (D / W) := mul_lt_mul_of_pos_right hab hDW
  have hdiv : a * D / W < b * D / W := by simpa only [mul_div_assoc] using hmul
  linarith [mul_lt_mul_of_pos_left hdiv h1α]

/-- Appendix C (`app:null`): when `r₀ < r̄` and `0 < r̄` (in particular whenever `W - r₀ N > 0`
and `W > 0` with `N > 0`), the effective exponent `α_eff = α + (1 - α) r₀ / r̄` is strictly
increasing in `α`. -/
theorem prop_null_alpha_eff_strictMono_alpha {r_bar r₀ : ℝ}
    (hr : 0 < r_bar) (hlt : r₀ < r_bar) :
    StrictMono (fun α : ℝ => α + (1 - α) * (r₀ / r_bar)) := by
  intro a b hab
  dsimp only
  have hslope : 0 < 1 - r₀ / r_bar := sub_pos.mpr ((div_lt_one hr).mpr hlt)
  have heq : ∀ x : ℝ, x + (1 - x) * (r₀ / r_bar) = r₀ / r_bar + x * (1 - r₀ / r_bar) := by
    intro x; ring
  rw [heq a, heq b]
  linarith [mul_lt_mul_of_pos_right hab hslope]

/-- Appendix C (`sec:null`): for `α ≥ 0` and `lam * D ≤ W` (`0 < W`), lowering `α` cannot push
`α_eff` below its `α = 0` value `lam * D / W`. -/
theorem prop_null_lambda_alpha_eff_ge_at_zero {W lam D α : ℝ}
    (hW : 0 < W) (hα : 0 ≤ α) (hle : lam * D ≤ W) :
    lam * D / W ≤ α + (1 - α) * (lam * D / W) := by
  have hratio : lam * D / W ≤ 1 := (div_le_one hW).mpr hle
  have hnonneg : 0 ≤ α * (1 - lam * D / W) := mul_nonneg hα (sub_nonneg.mpr hratio)
  have heq : α + (1 - α) * (lam * D / W) - lam * D / W = α * (1 - lam * D / W) := by ring
  linarith

/-- Appendix H (`app:uncert`): a perturbation `ΔW = tol_half * √N` producing shift `tol_half`
on `Z_{1/2}` produces shift `tol_half * N^(3/10)` on `Z_{1/5}` (in particular `0.005 * N^(0.3)`). -/
theorem app_h_rounding_tolerance_scaling {W N tol_half : ℝ} (hN : 0 < N) :
    let ΔW := tol_half * Real.sqrt N
    Z_alpha (W + ΔW) N (1 / 2) - Z_alpha W N (1 / 2) = tol_half ∧
    Z_alpha (W + ΔW) N (1 / 5) - Z_alpha W N (1 / 5) = tol_half * N ^ ((3 : ℝ) / 10) := by
  intro ΔW
  have h1 := (app_h_rounding_shift (W := W) (ΔW := ΔW) (N := N) (α := 1 / 2) hN).1
  have h2 := (app_h_rounding_shift (W := W) (ΔW := ΔW) (N := N) (α := 1 / 5) hN).1
  refine ⟨?_, ?_⟩
  · rw [h1]
    dsimp [ΔW]
    rw [Real.sqrt_eq_rpow]
    exact mul_div_cancel_right₀ tol_half (Real.rpow_pos_of_pos hN _).ne'
  · rw [h2]
    dsimp [ΔW]
    rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hN]
    norm_num

/-- Appendix H (`app:uncert`): exact numerical brackets for the scaled `Z_{1/5}` rounding
tolerance `0.005 * N^(0.3)` (`0.06`–`0.11` for `N ∈ [5000, 30000]`), pairwise `±0.05 WAR`
rounding bounds (`0.013`–`0.018`), and sampling SDs at `σ = 0.065, α = 0.2` (`0.64`–`1.27`
for `N ∈ [2000, 20000]`, and `√2 * σ ≈ 0.09`). -/
theorem app_h_rounding_and_sampling_bounds :
    ((64 / 1000 : ℝ) < (5 / 1000 : ℝ) * (5000 : ℝ) ^ ((3 : ℝ) / 10) ∧
      (5 / 1000 : ℝ) * (5000 : ℝ) ^ ((3 : ℝ) / 10) < (65 / 1000 : ℝ)) ∧
    ((11 / 100 : ℝ) < (5 / 1000 : ℝ) * (30000 : ℝ) ^ ((3 : ℝ) / 10) ∧
      (5 / 1000 : ℝ) * (30000 : ℝ) ^ ((3 : ℝ) / 10) < (111 / 1000 : ℝ)) ∧
    ((125 / 10000 : ℝ) < (1 / 10 : ℝ) / (30000 : ℝ) ^ ((1 : ℝ) / 5) ∧
      (1 / 10 : ℝ) / (30000 : ℝ) ^ ((1 : ℝ) / 5) < (13 / 1000 : ℝ)) ∧
    ((18 / 1000 : ℝ) < (1 / 10 : ℝ) / (5000 : ℝ) ^ ((1 : ℝ) / 5) ∧
      (1 / 10 : ℝ) / (5000 : ℝ) ^ ((1 : ℝ) / 5) < (185 / 10000 : ℝ)) ∧
    ((635 / 1000 : ℝ) < (65 / 1000 : ℝ) * (2000 : ℝ) ^ ((3 : ℝ) / 10) ∧
      (65 / 1000 : ℝ) * (2000 : ℝ) ^ ((3 : ℝ) / 10) < (64 / 100 : ℝ)) ∧
    ((1265 / 1000 : ℝ) < (65 / 1000 : ℝ) * (20000 : ℝ) ^ ((3 : ℝ) / 10) ∧
      (65 / 1000 : ℝ) * (20000 : ℝ) ^ ((3 : ℝ) / 10) < (127 / 100 : ℝ)) ∧
    ((9 / 100 : ℝ) < Real.sqrt 2 * (65 / 1000 : ℝ) ∧
      Real.sqrt 2 * (65 / 1000 : ℝ) < (92 / 1000 : ℝ)) := by
  have h5k_lo : (1285 / 100 : ℝ) < (5000 : ℝ) ^ ((3 : ℝ) / 10) := by
    simpa using lt_rpow_div_nat (a := (1285 / 100 : ℝ)) (b := (5000 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h5k_hi : (5000 : ℝ) ^ ((3 : ℝ) / 10) < (13 : ℝ) := by
    simpa using rpow_div_nat_lt (a := (5000 : ℝ)) (b := (13 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h30k_lo : (22 : ℝ) < (30000 : ℝ) ^ ((3 : ℝ) / 10) := by
    simpa using lt_rpow_div_nat (a := (22 : ℝ)) (b := (30000 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h30k_hi : (30000 : ℝ) ^ ((3 : ℝ) / 10) < (111 / 5 : ℝ) := by
    simpa using rpow_div_nat_lt (a := (30000 : ℝ)) (b := (111 / 5 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hp30k_lo : (100 / 13 : ℝ) < (30000 : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa using lt_rpow_div_nat (a := (100 / 13 : ℝ)) (b := (30000 : ℝ)) 1 5
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hp30k_hi : (30000 : ℝ) ^ ((1 : ℝ) / 5) < (1000 / 125 : ℝ) := by
    simpa using rpow_div_nat_lt (a := (30000 : ℝ)) (b := (1000 / 125 : ℝ)) 1 5
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hp30k_pos : 0 < (30000 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by norm_num) _
  have hp5k_lo : (1000 / 185 : ℝ) < (5000 : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa using lt_rpow_div_nat (a := (1000 / 185 : ℝ)) (b := (5000 : ℝ)) 1 5
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hp5k_hi : (5000 : ℝ) ^ ((1 : ℝ) / 5) < (100 / 18 : ℝ) := by
    simpa using rpow_div_nat_lt (a := (5000 : ℝ)) (b := (100 / 18 : ℝ)) 1 5
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hp5k_pos : 0 < (5000 : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by norm_num) _
  have hs2k_lo : (127 / 13 : ℝ) < (2000 : ℝ) ^ ((3 : ℝ) / 10) := by
    simpa using lt_rpow_div_nat (a := (127 / 13 : ℝ)) (b := (2000 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hs2k_hi : (2000 : ℝ) ^ ((3 : ℝ) / 10) < (128 / 13 : ℝ) := by
    simpa using rpow_div_nat_lt (a := (2000 : ℝ)) (b := (128 / 13 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hs20k_lo : (253 / 13 : ℝ) < (20000 : ℝ) ^ ((3 : ℝ) / 10) := by
    simpa using lt_rpow_div_nat (a := (253 / 13 : ℝ)) (b := (20000 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hs20k_hi : (20000 : ℝ) ^ ((3 : ℝ) / 10) < (254 / 13 : ℝ) := by
    simpa using rpow_div_nat_lt (a := (20000 : ℝ)) (b := (254 / 13 : ℝ)) 3 10
      (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hsqrt2_lo : (90 / 65 : ℝ) < Real.sqrt 2 := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((90 / 65 : ℝ) ^ 2) < 2)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hsqrt2_hi : Real.sqrt 2 < (92 / 65 : ℝ) := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (92 / 65 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨(lt_div_iff₀ hp30k_pos).mpr (by linarith), (div_lt_iff₀ hp30k_pos).mpr (by linarith)⟩,
    ⟨(lt_div_iff₀ hp5k_pos).mpr (by linarith), (div_lt_iff₀ hp5k_pos).mpr (by linarith)⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Appendix H (`app:uncert`): non-positive orthant counterpart to `app_h_twoway_rounding_bound`
by odd symmetry. -/
theorem app_h_twoway_rounding_bound_both_nonpos {W₁ δ₁ N₁ W₂ δ₂ N₂ α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hW₁ : W₁ ≤ 0) (hW₂ : W₂ ≤ 0) (hW₁' : W₁ + δ₁ ≤ 0) (hW₂' : W₂ + δ₂ ≤ 0) :
    |Z_twoway (W₁ + δ₁) N₁ (W₂ + δ₂) N₂ α - Z_twoway W₁ N₁ W₂ N₂ α| ≤
      ((|δ₁| / N₁ ^ α) ^ gamma α + (|δ₂| / N₂ ^ α) ^ gamma α) ^ (1 / gamma α) ∧
    ((|δ₁| / N₁ ^ α) ^ gamma α + (|δ₂| / N₂ ^ α) ^ gamma α) ^ (1 / gamma α) ≤
      |δ₁| / N₁ ^ α + |δ₂| / N₂ ^ α := by
  have hpos := app_h_twoway_rounding_bound (W₁ := -W₁) (δ₁ := -δ₁) (N₁ := N₁)
    (W₂ := -W₂) (δ₂ := -δ₂) (N₂ := N₂) h0 h1 hN₁ hN₂
    (neg_nonneg.mpr hW₁) (neg_nonneg.mpr hW₂) (by linarith) (by linarith)
  have heq1 : Z_twoway (-W₁ + -δ₁) N₁ (-W₂ + -δ₂) N₂ α =
      -Z_twoway (W₁ + δ₁) N₁ (W₂ + δ₂) N₂ α := by
    rw [show -W₁ + -δ₁ = -(W₁ + δ₁) by ring, show -W₂ + -δ₂ = -(W₂ + δ₂) by ring]
    exact Z_twoway_odd_symm (W₁ + δ₁) N₁ (W₂ + δ₂) N₂ α
  have heq2 : Z_twoway (-W₁) N₁ (-W₂) N₂ α = -Z_twoway W₁ N₁ W₂ N₂ α :=
    Z_twoway_odd_symm W₁ N₁ W₂ N₂ α
  rw [heq1, heq2, abs_neg, abs_neg] at hpos
  simpa only [show -Z_twoway (W₁ + δ₁) N₁ (W₂ + δ₂) N₂ α - -Z_twoway W₁ N₁ W₂ N₂ α =
    -(Z_twoway (W₁ + δ₁) N₁ (W₂ + δ₂) N₂ α - Z_twoway W₁ N₁ W₂ N₂ α) by ring, abs_neg] using hpos

/-- Section 5.5 (`sec:forecast`): when `k_r + n_r > 0`, ranking by the two-equation forecast
`r_f * N_f` is equivalent to ranking by `Z_alpha W N α*` with `α* = 1 - (k_N + n_N)/(k_r + n_r)`. -/
theorem prop_target_two_equation_order_equiv
    {W₁ N₁ r_f₁ N_f₁ W₂ N₂ r_f₂ N_f₂ k₀ k_r k_N n₀ n_r n_N : ℝ}
    (hW₁ : 0 < W₁) (hN₁ : 0 < N₁) (hrf₁ : 0 < r_f₁) (hNf₁ : 0 < N_f₁)
    (hW₂ : 0 < W₂) (hN₂ : 0 < N₂) (hrf₂ : 0 < r_f₂) (hNf₂ : 0 < N_f₂)
    (hkr : 0 < k_r + n_r)
    (hr₁ : Real.log r_f₁ = k₀ + k_r * Real.log (W₁ / N₁) + k_N * Real.log N₁)
    (hN₁_eq : Real.log N_f₁ = n₀ + n_r * Real.log (W₁ / N₁) + n_N * Real.log N₁)
    (hr₂ : Real.log r_f₂ = k₀ + k_r * Real.log (W₂ / N₂) + k_N * Real.log N₂)
    (hN₂_eq : Real.log N_f₂ = n₀ + n_r * Real.log (W₂ / N₂) + n_N * Real.log N₂) :
    let α_star := 1 - (k_N + n_N) / (k_r + n_r)
    r_f₁ * N_f₁ < r_f₂ * N_f₂ ↔ Z_alpha W₁ N₁ α_star < Z_alpha W₂ N₂ α_star := by
  intro α_star
  have hp₁ : 0 < r_f₁ * N_f₁ := mul_pos hrf₁ hNf₁
  have hp₂ : 0 < r_f₂ * N_f₂ := mul_pos hrf₂ hNf₂
  have hZ₁ : 0 < Z_alpha W₁ N₁ α_star := by unfold Z_alpha; positivity
  have hZ₂ : 0 < Z_alpha W₂ N₂ α_star := by unfold Z_alpha; positivity
  rw [← Real.log_lt_log_iff hp₁ hp₂,
      prop_target_two_equation hW₁ hN₁ hrf₁ hNf₁ hkr.ne' hr₁ hN₁_eq,
      prop_target_two_equation hW₂ hN₂ hrf₂ hNf₂ hkr.ne' hr₂ hN₂_eq,
      add_lt_add_iff_left, mul_lt_mul_iff_right₀ hkr,
      Real.log_lt_log_iff hZ₁ hZ₂]

/-- Appendix B (`app:twoway`): for `α ∈ (1/2, 1)` (`γ > 2`), the second partial derivative
of `I_{α,k}` at `W_k = 0` exists and equals `0`. -/
theorem I_twoway_second_deriv_at_zero_of_half_lt {PA W_pitch BF α : ℝ}
    (hhalf : 1 / 2 < α) (h1 : α < 1) :
    HasDerivAt (deriv (fun t => I_twoway t PA W_pitch BF α)) 0 0 := by
  have hg1 : 1 < gamma α := one_lt_gamma (by linarith) h1
  have hg2 : 2 < gamma α := by
    unfold gamma
    rw [lt_div_iff₀ (sub_pos.mpr h1)]
    linarith
  have hderiv_eq : deriv (fun t => I_twoway t PA W_pitch BF α) =
      fun t => (gamma α * |t| ^ (gamma α - 1)) / PA ^ (gamma α - 1) := by
    ext t
    have hd : HasDerivAt (fun u => I_twoway u PA W_pitch BF α)
        (gamma α * |t| ^ (gamma α - 1) / PA ^ (gamma α - 1)) t := by
      unfold I_twoway
      exact ((signedPow_hasDerivAt hg1 t).div_const _).add_const _
    exact hd.deriv
  rw [hderiv_eq]
  have hd0 := (signedPow_deriv_hasDerivAt_of_two_lt hg2 0).div_const (PA ^ (gamma α - 1))
  have hzero : (gamma α * (gamma α - 1) * signedPow 0 (gamma α - 2)) / PA ^ (gamma α - 1) = 0 := by
    rw [signedPow_zero_left (by linarith)]
    ring
  rwa [hzero] at hd0

/-! ### 15.14 Deep Audit Additions: Spearman Unimodality, LIL Running-Max Bridge, Unconditional χ² Calibration, Two-Way Sign & Regularity Polish, and Remaining Numerical Brackets -/

section TargetSpearman

private noncomputable def midRankZ {ι : Type*} (W N : ι → ℝ) (s : Finset ι) (α : ℝ) (i : ι) : ℝ :=
  ∑ j ∈ s, pairConc (W i) (N i) (W j) (N j) α

private lemma pairConc_self (W N α : ℝ) : pairConc W N W N α = 1 / 2 := by
  unfold pairConc
  simp

private lemma pairConc_add_symm (W₁ N₁ W₂ N₂ α : ℝ) :
    pairConc W₁ N₁ W₂ N₂ α + pairConc W₂ N₂ W₁ N₁ α = 1 := by
  unfold pairConc
  rcases lt_trichotomy (Z_alpha W₁ N₁ α) (Z_alpha W₂ N₂ α) with hlt | heq | hgt
  · have hgt' : Z_alpha W₂ N₂ α > Z_alpha W₁ N₁ α := hlt
    simp [not_lt.mpr hlt.le, hlt.ne, hgt']
  · simp [heq]; norm_num
  · have hlt' : ¬ (Z_alpha W₂ N₂ α > Z_alpha W₁ N₁ α) := not_lt.mpr hgt.le
    simp [hgt, hlt', hgt.ne]

private lemma midRankZ_sum_const {ι : Type*} (W N : ι → ℝ) (s : Finset ι) (α : ℝ) :
    ∑ i ∈ s, midRankZ W N s α i = (s.card : ℝ) ^ 2 / 2 := by
  have h1 : 2 * ∑ i ∈ s, midRankZ W N s α i = (s.card : ℝ) ^ 2 := by
    calc 2 * ∑ i ∈ s, midRankZ W N s α i
        = ∑ i ∈ s, ∑ j ∈ s, pairConc (W i) (N i) (W j) (N j) α +
          ∑ i ∈ s, ∑ j ∈ s, pairConc (W i) (N i) (W j) (N j) α := by
            unfold midRankZ; ring
      _ = ∑ i ∈ s, ∑ j ∈ s, pairConc (W i) (N i) (W j) (N j) α +
          ∑ i ∈ s, ∑ j ∈ s, pairConc (W j) (N j) (W i) (N i) α := by
            congr 1; exact Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j ∈ s, (pairConc (W i) (N i) (W j) (N j) α +
            pairConc (W j) (N j) (W i) (N i) α) := by
            simp only [← Finset.sum_add_distrib]
      _ = ∑ _i ∈ s, ∑ _j ∈ s, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              pairConc_add_symm (W i) (N i) (W j) (N j) α
      _ = (s.card : ℝ) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, pow_two]
  linarith

private lemma midRankZ_cov_eq {ι : Type*} (W N Y : ι → ℝ) (s : Finset ι) (α : ℝ) :
    ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * Y i =
      ∑ i ∈ s, ∑ j ∈ s with Y j < Y i,
        (Y i - Y j) * (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) := by
  let g : ι → ι → ℝ := fun i j => (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * (Y i - Y j)
  have hanti : ∀ i j, g j i = g i j := by
    intro i j
    dsimp [g]
    have hsym := pairConc_add_symm (W i) (N i) (W j) (N j) α
    have hsub : pairConc (W j) (N j) (W i) (N i) α - 1 / 2 =
        -(pairConc (W i) (N i) (W j) (N j) α - 1 / 2) := by linarith
    rw [hsub]
    ring
  have hlhs : 2 * ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * Y i =
      ∑ i ∈ s, ∑ j ∈ s, g i j := by
    have hterm : ∀ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * Y i =
        ∑ j ∈ s, (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y i := by
      intro i _
      unfold midRankZ
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hswap : ∑ i ∈ s, ∑ j ∈ s, (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y i =
        ∑ i ∈ s, ∑ j ∈ s, -(pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y j := by
      calc ∑ i ∈ s, ∑ j ∈ s, (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y i
          = ∑ j ∈ s, ∑ i ∈ s, (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y i := Finset.sum_comm
        _ = ∑ i ∈ s, ∑ j ∈ s, (pairConc (W j) (N j) (W i) (N i) α - 1 / 2) * Y j := rfl
        _ = ∑ i ∈ s, ∑ j ∈ s, -(pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hsym := pairConc_add_symm (W i) (N i) (W j) (N j) α
            have hsub : pairConc (W j) (N j) (W i) (N i) α - 1 / 2 =
                -(pairConc (W i) (N i) (W j) (N j) α - 1 / 2) := by linarith
            rw [hsub]
    calc 2 * ∑ i ∈ s, ∑ j ∈ s, (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y i
        = (∑ i ∈ s, ∑ j ∈ s, (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y i) +
          (∑ i ∈ s, ∑ j ∈ s, -(pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y j) := by
            conv_rhs => rw [← hswap]
            ring
      _ = ∑ i ∈ s, ∑ j ∈ s, ((pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y i +
            -(pairConc (W i) (N i) (W j) (N j) α - 1 / 2) * Y j) := by
            simp only [← Finset.sum_add_distrib]
      _ = ∑ i ∈ s, ∑ j ∈ s, g i j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            dsimp [g]; ring
  have hrhs : ∑ i ∈ s, ∑ j ∈ s, g i j =
      2 * ∑ i ∈ s, ∑ j ∈ s with Y j < Y i, g i j := by
    have hsplit : ∀ i ∈ s, ∑ j ∈ s, g i j =
        (∑ j ∈ s with Y j < Y i, g i j) + (∑ j ∈ s with Y i < Y j, g i j) := by
      intro i _
      have h1 : ∑ j ∈ s, g i j = (∑ j ∈ s with Y j < Y i, g i j) +
          (∑ j ∈ s with ¬ (Y j < Y i), g i j) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have h2 : ∑ j ∈ s with ¬ (Y j < Y i), g i j =
          (∑ j ∈ s with ¬ (Y j < Y i) ∧ Y j = Y i, g i j) +
          (∑ j ∈ s with ¬ (Y j < Y i) ∧ Y j ≠ Y i, g i j) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun j => ¬ (Y j < Y i)) (fun j => Y j = Y i)]
        simp [Finset.filter_filter]
      have heq0 : ∑ j ∈ s with ¬ (Y j < Y i) ∧ Y j = Y i, g i j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_filter] at hj
        dsimp [g]
        rw [hj.2.2, sub_self, mul_zero]
      have hfilt : (s.filter fun j => ¬ (Y j < Y i) ∧ Y j ≠ Y i) = s.filter fun j => Y i < Y j := by
        ext j; simp only [Finset.mem_filter, not_lt]
        exact ⟨fun ⟨h1', h2', h3'⟩ => ⟨h1', lt_of_le_of_ne h2' h3'.symm⟩,
               fun ⟨h1', h2'⟩ => ⟨h1', h2'.le, h2'.ne'⟩⟩
      rw [h1, h2, heq0, zero_add, hfilt]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hswap2 : (∑ i ∈ s, ∑ j ∈ s with Y i < Y j, g i j) =
        ∑ i ∈ s, ∑ j ∈ s with Y j < Y i, g i j := by
      simp only [Finset.sum_filter]
      calc ∑ i ∈ s, ∑ j ∈ s, (if Y i < Y j then g i j else 0)
          = ∑ j ∈ s, ∑ i ∈ s, (if Y i < Y j then g i j else 0) := Finset.sum_comm
        _ = ∑ j ∈ s, ∑ i ∈ s, (if Y i < Y j then g j i else 0) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [hanti]
        _ = ∑ i ∈ s, ∑ j ∈ s, (if Y j < Y i then g i j else 0) := rfl
    rw [hswap2]
    ring
  have heq : ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * Y i =
      ∑ i ∈ s, ∑ j ∈ s with Y j < Y i, g i j := by linarith
  rw [heq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp [g]; ring

private lemma midRankZ_sum_sq_of_inj {ι : Type*} :
    ∀ n : ℕ, ∀ (s : Finset ι) (f : ι → ℝ), s.card = n → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ f j) →
      ∑ i ∈ s, (∑ j ∈ s, if f i > f j then (1 : ℝ) else if f i = f j then 1 / 2 else 0) ^ 2 =
        (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 12 := by
  classical
  intro n
  induction n with
  | zero =>
    intro s f hs _
    rw [Finset.card_eq_zero.mp hs]
    simp
  | succ k ih =>
    intro s f hs hinj
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image f hne
    let s' := s.erase m
    have hs'_card : s'.card = k := by
      dsimp [s']; rw [Finset.card_erase_of_mem hm, hs]; simp
    have hs'_inj : ∀ i ∈ s', ∀ j ∈ s', i ≠ j → f i ≠ f j :=
      fun i hi j hj hij => hinj i (Finset.erase_subset m s hi) j (Finset.erase_subset m s hj) hij
    have hm_term : (∑ j ∈ s, if f m > f j then (1 : ℝ) else if f m = f j then 1 / 2 else 0) =
        (k : ℝ) + 1 / 2 := by
      rw [← Finset.add_sum_erase s _ hm]
      have hself : (if f m > f m then (1 : ℝ) else if f m = f m then 1 / 2 else 0) = 1 / 2 := by
        simp
      have hrest : ∑ j ∈ s', (if f m > f j then (1 : ℝ) else if f m = f j then 1 / 2 else 0) =
          (k : ℝ) := by
        have hterm : ∀ j ∈ s',
            (if f m > f j then (1 : ℝ) else if f m = f j then 1 / 2 else 0) = (1 : ℝ) := by
          intro j hj
          have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
          have hj_s : j ∈ s := (Finset.mem_erase.mp hj).2
          have hlt : f j < f m := lt_of_le_of_ne (hmax j hj_s) (hinj j hj_s m hm hjm)
          simp [hlt]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hs'_card, nsmul_eq_mul, mul_one]
      rw [hself, hrest]; ring
    have hother : ∀ i ∈ s',
        (∑ j ∈ s, if f i > f j then (1 : ℝ) else if f i = f j then 1 / 2 else 0) =
          ∑ j ∈ s', if f i > f j then (1 : ℝ) else if f i = f j then 1 / 2 else 0 := by
      intro i hi
      rw [← Finset.add_sum_erase s _ hm]
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      have hi_s : i ∈ s := (Finset.mem_erase.mp hi).2
      have hlt : f i < f m := lt_of_le_of_ne (hmax i hi_s) (hinj i hi_s m hm him)
      have hm0 : (if f i > f m then (1 : ℝ) else if f i = f m then 1 / 2 else 0) = 0 := by
        simp [not_lt.mpr hlt.le, hlt.ne]
      rw [hm0, zero_add]
    rw [← Finset.add_sum_erase s _ hm, hm_term]
    have hsum_eq : ∑ i ∈ s', (∑ j ∈ s, if f i > f j then (1 : ℝ) else if f i = f j then 1 / 2 else 0) ^ 2 =
        ∑ i ∈ s', (∑ j ∈ s', if f i > f j then (1 : ℝ) else if f i = f j then 1 / 2 else 0) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hother i hi]
    rw [hsum_eq, ih s' f hs'_card hs'_inj, Nat.cast_succ]
    ring

private lemma midRankZ_var_of_inj {ι : Type*} (W N : ι → ℝ) (s : Finset ι) (α : ℝ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Z_alpha (W i) (N i) α ≠ Z_alpha (W j) (N j) α) :
    ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) ^ 2 =
      (s.card : ℝ) * ((s.card : ℝ) ^ 2 - 1) / 12 := by
  have hsq : ∑ i ∈ s, (midRankZ W N s α i) ^ 2 =
      (s.card : ℝ) * (4 * (s.card : ℝ) ^ 2 - 1) / 12 := by
    have h := midRankZ_sum_sq_of_inj s.card s (fun i => Z_alpha (W i) (N i) α) rfl hinj
    simpa [midRankZ, pairConc] using h
  have hsum := midRankZ_sum_const W N s α
  have hexp : ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) ^ 2 =
      (∑ i ∈ s, (midRankZ W N s α i) ^ 2) -
        (s.card : ℝ) * (∑ i ∈ s, midRankZ W N s α i) +
        (s.card : ℝ) * ((s.card : ℝ) / 2) ^ 2 := by
    have hterm : ∀ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) ^ 2 =
        (midRankZ W N s α i) ^ 2 - (s.card : ℝ) * midRankZ W N s α i + ((s.card : ℝ) / 2) ^ 2 := by
      intro i _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hsq, hsum]
  ring

/-- Sec. 3.2 (`sec:target`), Sec. 5.1 (`sec:benchmarks`), & Sec. 5.5 (`sec:forecast`):
for ANY real-valued target `Y` strictly ordered by `Z_{α*}` on positive careers `(W_i, N_i)`
(`Y j < Y i → Z_{α*}(j) < Z_{α*}(i)`), the Spearman rank-covariance numerator
`∑_i (midRank(Z_α)_i - n/2) (Y_i - Ȳ)` is unimodal around `α*` (monotone non-decreasing on
`(-∞, α*]`, non-increasing on `[α*, ∞)`) and maximized on `[0, 1]` at `max 0 (min 1 α*)`. -/
theorem prop_target_spearman_cov_unimodal_clipped_max {ι : Type*} (s : Finset ι)
    (W N Y : ι → ℝ) (α_star : ℝ)
    (hW : ∀ i ∈ s, 0 < W i) (hN : ∀ i ∈ s, 0 < N i)
    (hord : ∀ i ∈ s, ∀ j ∈ s, Y j < Y i →
      Z_alpha (W j) (N j) α_star < Z_alpha (W i) (N i) α_star) :
    let Ybar : ℝ := (∑ i ∈ s, Y i) / (s.card : ℝ)
    let covR : ℝ → ℝ := fun α =>
      ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * (Y i - Ybar)
    MonotoneOn covR (Iic α_star) ∧
    AntitoneOn covR (Ici α_star) ∧
    (∀ α : ℝ, covR α ≤ covR α_star) ∧
    (let α_clip := max (0 : ℝ) (min (1 : ℝ) α_star)
     α_clip ∈ Icc (0 : ℝ) 1 ∧ ∀ α ∈ Icc (0 : ℝ) 1, covR α ≤ covR α_clip) := by
  intro Ybar covR
  have hcov_eq : ∀ α : ℝ, covR α =
      ∑ i ∈ s, ∑ j ∈ s with Y j < Y i,
        (Y i - Y j) * (pairConc (W i) (N i) (W j) (N j) α - 1 / 2) := by
    intro α
    have hmean_zero : ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, midRankZ_sum_const]
      ring
    have hshift : covR α = ∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * Y i := by
      dsimp [covR]
      have hterm : ∀ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * (Y i - Ybar) =
          (midRankZ W N s α i - (s.card : ℝ) / 2) * Y i -
          Ybar * (midRankZ W N s α i - (s.card : ℝ) / 2) := by
        intro i _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean_zero,
          mul_zero, sub_zero]
    rw [hshift]
    exact midRankZ_cov_eq W N Y s α
  have hmono : MonotoneOn covR (Iic α_star) := by
    intro a ha b hb hab
    rw [hcov_eq a, hcov_eq b]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hpc := (pairConc_unimodal_of_star (hW i hi) (hN i hi) (hW j hj.1) (hN j hj.1)
      (hord i hi j hj.1 hj.2)).1 ha hb hab
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hj.2).le
  have hanti : AntitoneOn covR (Ici α_star) := by
    intro a ha b hb hab
    rw [hcov_eq a, hcov_eq b]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hpc := (pairConc_unimodal_of_star (hW i hi) (hN i hi) (hW j hj.1) (hN j hj.1)
      (hord i hi j hj.1 hj.2)).2.1 ha hb hab
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr hj.2).le
  have hmax : ∀ α : ℝ, covR α ≤ covR α_star := by
    intro α
    rcases le_total α α_star with hle | hge
    · exact hmono hle Set.right_mem_Iic hle
    · exact hanti Set.left_mem_Ici hge hge
  refine ⟨hmono, hanti, hmax, ?_⟩
  intro α_clip
  have hclip_mem : α_clip ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨hclip_mem, fun α hα => ?_⟩
  rcases le_total α_star 0 with hle0 | hge0
  · have hclip0 : α_clip = 0 := by
      dsimp [α_clip]; rw [min_eq_right (by linarith), max_eq_left hle0]
    rw [hclip0]
    exact hanti hle0 (hle0.trans hα.1) hα.1
  · rcases le_total α_star 1 with hle1 | hge1
    · have hclip_star : α_clip = α_star := by
        dsimp [α_clip]; rw [min_eq_right hle1, max_eq_right hge0]
      rw [hclip_star]
      exact hmax α
    · have hclip1 : α_clip = 1 := by
        dsimp [α_clip]; rw [min_eq_left hge1]; norm_num
      rw [hclip1]
      exact hmono (hα.2.trans hge1) hge1 hα.2

/-- Sec. 3.2 (`sec:target`): normalized Spearman rank correlation `ρ(α)` for a real target `Y`
ordered by `Z_{α*}` is unimodal and maximized on `[0, 1]` at `max 0 (min 1 α*)` across any
tie-free exponent comparison. -/
theorem prop_target_spearman_rho_unimodal_clipped_max {ι : Type*} (s : Finset ι)
    (W N Y : ι → ℝ) (α_star : ℝ)
    (hW : ∀ i ∈ s, 0 < W i) (hN : ∀ i ∈ s, 0 < N i)
    (hord : ∀ i ∈ s, ∀ j ∈ s, Y j < Y i →
      Z_alpha (W j) (N j) α_star < Z_alpha (W i) (N i) α_star)
    (hY_nontriv : ∃ i ∈ s, ∃ j ∈ s, Y i ≠ Y j) :
    let Ybar : ℝ := (∑ i ∈ s, Y i) / (s.card : ℝ)
    let ρ : ℝ → ℝ := fun α =>
      (∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) * (Y i - Ybar)) /
        Real.sqrt ((∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) ^ 2) *
          (∑ i ∈ s, (Y i - Ybar) ^ 2))
    ∀ {α₁ α₂ : ℝ},
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Z_alpha (W i) (N i) α₁ ≠ Z_alpha (W j) (N j) α₁) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Z_alpha (W i) (N i) α₂ ≠ Z_alpha (W j) (N j) α₂) →
      ((α₁ ≤ α₂ ∧ α₂ ≤ α_star) ∨ (α_star ≤ α₂ ∧ α₂ ≤ α₁) → ρ α₁ ≤ ρ α₂) ∧
      ((∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Z_alpha (W i) (N i) (max (0 : ℝ) (min (1 : ℝ) α_star)) ≠
          Z_alpha (W j) (N j) (max (0 : ℝ) (min (1 : ℝ) α_star))) →
        α₁ ∈ Icc (0 : ℝ) 1 → ρ α₁ ≤ ρ (max (0 : ℝ) (min (1 : ℝ) α_star))) := by
  intro Ybar ρ α₁ α₂ hinj₁ hinj₂
  obtain ⟨i0, hi0, j0, hj0, hne0⟩ := hY_nontriv
  have hcard_ge2 : 2 ≤ s.card := by
    by_contra hlt
    have hle1 : s.card ≤ 1 := by omega
    rw [Finset.card_le_one] at hle1
    exact hne0 (congrArg Y (hle1 i0 hi0 j0 hj0))
  have hcard_gt1 : (1 : ℝ) < s.card := by exact_mod_cast (by omega : 1 < s.card)
  have hvarR_pos : 0 < (s.card : ℝ) * ((s.card : ℝ) ^ 2 - 1) / 12 := by
    have h1 : 0 < (s.card : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hvarY_pos : 0 < ∑ i ∈ s, (Y i - Ybar) ^ 2 := by
    have hnn : ∀ i ∈ s, 0 ≤ (Y i - Ybar) ^ 2 := fun i _ => sq_nonneg _
    by_cases h1 : Y i0 = Ybar
    · have hj_ne : Y j0 - Ybar ≠ 0 := by intro h; apply hne0; linarith
      exact (sq_pos_of_ne_zero hj_ne).trans_le (Finset.single_le_sum hnn hj0)
    · exact (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)).trans_le (Finset.single_le_sum hnn hi0)
  have hden_eq : ∀ α : ℝ,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Z_alpha (W i) (N i) α ≠ Z_alpha (W j) (N j) α) →
      Real.sqrt ((∑ i ∈ s, (midRankZ W N s α i - (s.card : ℝ) / 2) ^ 2) *
        (∑ i ∈ s, (Y i - Ybar) ^ 2)) =
      Real.sqrt (((s.card : ℝ) * ((s.card : ℝ) ^ 2 - 1) / 12) *
        (∑ i ∈ s, (Y i - Ybar) ^ 2)) := by
    intro α hinj
    rw [midRankZ_var_of_inj W N s α hinj]
  set D : ℝ := Real.sqrt (((s.card : ℝ) * ((s.card : ℝ) ^ 2 - 1) / 12) *
    (∑ i ∈ s, (Y i - Ybar) ^ 2))
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (mul_pos hvarR_pos hvarY_pos)
  obtain ⟨hmono, hanti, _, hclip_mem, hclip_max⟩ :=
    prop_target_spearman_cov_unimodal_clipped_max s W N Y α_star hW hN hord
  refine ⟨fun hdir => ?_, fun hinj_clip hα1_mem => ?_⟩
  · have hcov_le :
        ∑ i ∈ s, (midRankZ W N s α₁ i - (s.card : ℝ) / 2) * (Y i - Ybar) ≤
        ∑ i ∈ s, (midRankZ W N s α₂ i - (s.card : ℝ) / 2) * (Y i - Ybar) := by
      rcases hdir with ⟨h12, h2s⟩ | ⟨hs2, h21⟩
      · exact hmono (h12.trans h2s) h2s h12
      · exact hanti hs2 (hs2.trans h21) h21
    dsimp [ρ]
    rw [hden_eq α₁ hinj₁, hden_eq α₂ hinj₂]
    exact div_le_div_of_nonneg_right hcov_le hD_pos.le
  · have hcov_le := hclip_max α₁ hα1_mem
    dsimp [ρ]
    rw [hden_eq α₁ hinj₁, hden_eq (max (0 : ℝ) (min (1 : ℝ) α_star)) hinj_clip]
    exact div_le_div_of_nonneg_right hcov_le hD_pos.le

end TargetSpearman

section LILRunningMax

private noncomputable def lilBound (σ : ℝ) (n : ℕ) : ℝ :=
  σ * Real.sqrt (2 * Real.log (Real.log n))

private lemma log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (Real.log n) := by
  have hexp : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3le : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hgt : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le hexp h3le
  have hlog1 : 1 < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hgt
  exact Real.log_pos hlog1

private lemma lilBound_pos {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 3 ≤ n) :
    0 < lilBound σ n := by
  unfold lilBound
  exact mul_pos hσ (Real.sqrt_pos.mpr (mul_pos (by norm_num) (log_log_pos_of_three_le hn)))

private lemma lilBound_mono {σ : ℝ} (hσ : 0 < σ) {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    lilBound σ m ≤ lilBound σ n := by
  unfold lilBound
  have hm_pos : (0 : ℝ) < m := by positivity
  have hmn_r : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hexp3 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp : Real.exp 1 < (m : ℝ) := lt_of_lt_of_le hexp3 hm_ge3
  have hm_log1 : 1 < Real.log (m : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
  have hlog1 : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos hmn_r
  have hlog2 : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlog1
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hσ.le

private lemma tendsto_lilBound_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (lilBound σ) atTop atTop := by
  unfold lilBound
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog1 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hlog2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog1
  have h2log2 : Tendsto (fun n : ℕ => 2 * Real.log (Real.log (n : ℝ))) atTop atTop :=
    hlog2.const_mul_atTop (by norm_num)
  have hsqrt' : Tendsto (fun n : ℕ => Real.sqrt (2 * Real.log (Real.log (n : ℝ)))) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at h2log2 ⊢
    intro b
    obtain ⟨N, hN⟩ := h2log2 (max b 0 ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := Real.sqrt_le_sqrt (hN n hn)
    rw [Real.sqrt_sq (le_max_right b 0)] at h1
    exact (le_max_left b 0).trans h1
  exact hsqrt'.const_mul_atTop hσ

/-- Remark 2 (`rem:envelope`, L188): analytical running-maximum envelope bridge.
For any sequence `X : ℕ → ℝ` (representing `W(k)/√k`) satisfying the LIL upper bound and
attaining the LIL lower envelope along a sequence `k_m → ∞` with `b(k_{m+1})/b(k_m) → 1`,
the running maximum `M_n = max_{1 ≤ k ≤ n} X_k` grows asymptotically like
`b(n) = σ √(2 log log n)` (`M_n / b(n) → 1`). -/
theorem rem_envelope_lil_running_max_growth {σ : ℝ} (hσ : 0 < σ) (X : ℕ → ℝ)
    (h_upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, X k ≤ (1 + ε) * lilBound σ k)
    (h_lower : ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
        Tendsto (fun m => lilBound σ (k (m + 1)) / lilBound σ (k m)) atTop (𝓝 1) ∧
        ∀ᶠ m : ℕ in atTop, (1 - ε) * lilBound σ (k m) ≤ X (k m)) :
    let M : ℕ → ℝ := fun n => (Finset.Icc 1 (max n 1)).sup' (by simp) X
    Tendsto (fun n => M n / lilBound σ n) atTop (𝓝 1) := by
  intro M
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 5) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 5 := min_le_left _ _
  -- Upper bound: eventually M n ≤ (1 + δ) * lilBound σ n
  have h_up : ∃ N₁ : ℕ, ∀ n ≥ N₁, M n ≤ (1 + δ) * lilBound σ n := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (h_upper δ hδ_pos)
    let K₀ : ℕ := max K 3
    have hK₀_ge3 : 3 ≤ K₀ := le_max_right K 3
    have hK₀_ge1 : 1 ≤ K₀ := by omega
    have hdom := (tendsto_lilBound_atTop hσ).eventually_ge_atTop (M K₀ / (1 + δ))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hdom
    refine ⟨max K₀ N₁, fun n hn => ?_⟩
    have hn_ge_K₀ : K₀ ≤ n := (le_max_left K₀ N₁).trans hn
    have hn_ge_1 : 1 ≤ n := hK₀_ge1.trans hn_ge_K₀
    dsimp [M]
    rw [Finset.sup'_le_iff]
    intro j hj
    rw [Finset.mem_Icc, max_eq_left hn_ge_1] at hj
    by_cases hjK : j ≤ K₀
    · have hj_mem : j ∈ Finset.Icc 1 (max K₀ 1) :=
        Finset.mem_Icc.mpr ⟨hj.1, hjK.trans (le_max_left K₀ 1)⟩
      have hle_MK : X j ≤ M K₀ := Finset.le_sup' X hj_mem
      have hMK_le : M K₀ ≤ (1 + δ) * lilBound σ n := by
        have h1 := hN₁ n ((le_max_right K₀ N₁).trans hn)
        exact (div_le_iff₀ (by linarith : 0 < 1 + δ)).mp h1 |>.trans_eq (mul_comm _ _)
      exact hle_MK.trans hMK_le
    · have hj_ge_K : K ≤ j := (le_max_left K 3).trans (by omega)
      have hj_le_n : j ≤ n := hj.2
      have hXj := hK j hj_ge_K
      have hj_ge3 : 3 ≤ j := hK₀_ge3.trans (by omega)
      have hmono := lilBound_mono hσ hj_ge3 hj_le_n
      exact hXj.trans (mul_le_mul_of_nonneg_left hmono (by linarith))
  -- Lower bound: eventually (1 - ε / 2) * lilBound σ n ≤ M n
  have h_dn : ∃ N₂ : ℕ, ∀ n ≥ N₂, (1 - ε / 2) * lilBound σ n ≤ M n := by
    obtain ⟨k, hk_tend, hk_ratio, hk_low⟩ := h_lower δ hδ_pos
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hk_low
    have hk_ge3 := hk_tend.eventually_ge_atTop 3
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hk_ge3
    have h_ratio_close := hk_ratio.eventually (Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp h_ratio_close
    let m₀ : ℕ := max M₀ (max M₁ M₂)
    refine ⟨max (k m₀) 3, fun n hn => ?_⟩
    have hn_ge_km0 : k m₀ ≤ n := (le_max_left (k m₀) 3).trans hn
    have hn_ge3 : 3 ≤ n := (le_max_right (k m₀) 3).trans hn
    have hex_gt : ∃ j : ℕ, m₀ ≤ j ∧ n < k j := by
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (hk_tend.eventually_gt_atTop n)
      exact ⟨max m₀ J, le_max_left m₀ J, hJ _ (le_max_right m₀ J)⟩
    classical
    let j_gt : ℕ := Nat.find hex_gt
    have hj_spec : m₀ ≤ j_gt ∧ n < k j_gt := Nat.find_spec hex_gt
    have hj_pos : m₀ < j_gt := by
      rcases eq_or_lt_of_le hj_spec.1 with heq | hlt
      · exfalso; rw [← heq] at hj_spec; exact (not_lt_of_ge hn_ge_km0) hj_spec.2
      · exact hlt
    let m : ℕ := j_gt - 1
    have hm_ge_m0 : m₀ ≤ m := by omega
    have hm_lt : m < j_gt := by omega
    have hkm_le_n : k m ≤ n := by
      by_contra hnot
      have hgt : n < k m := lt_of_not_ge hnot
      exact Nat.find_min hex_gt hm_lt ⟨hm_ge_m0, hgt⟩
    have hn_lt_km1 : n < k (m + 1) := by
      have : m + 1 = j_gt := by omega
      rw [this]; exact hj_spec.2
    have hm_ge_M0 : M₀ ≤ m := (le_max_left M₀ _).trans hm_ge_m0
    have hm_ge_M1 : M₁ ≤ m := ((le_max_left M₁ M₂).trans (le_max_right M₀ _)).trans hm_ge_m0
    have hm_ge_M2 : M₂ ≤ m := ((le_max_right M₁ M₂).trans (le_max_right M₀ _)).trans hm_ge_m0
    have hkm_ge3 : 3 ≤ k m := hM₁ m hm_ge_M1
    have hkm_ge1 : 1 ≤ k m := by omega
    have hkm_mem : k m ∈ Finset.Icc 1 (max n 1) :=
      Finset.mem_Icc.mpr ⟨hkm_ge1, hkm_le_n.trans (le_max_left n 1)⟩
    have hX_le_M : X (k m) ≤ M n := Finset.le_sup' X hkm_mem
    have hX_low : (1 - δ) * lilBound σ (k m) ≤ X (k m) := hM₀ m hm_ge_M0
    have hrat_hi : lilBound σ (k (m + 1)) / lilBound σ (k m) < 1 + δ := (hM₂ m hm_ge_M2).2
    have hb_km_pos : 0 < lilBound σ (k m) := lilBound_pos hσ hkm_ge3
    have hb_km1_le : lilBound σ (k (m + 1)) ≤ (1 + δ) * lilBound σ (k m) :=
      (div_lt_iff₀ hb_km_pos).mp hrat_hi |>.le
    have hb_n_le : lilBound σ n ≤ lilBound σ (k (m + 1)) :=
      lilBound_mono hσ hn_ge3 hn_lt_km1.le
    have hb_n_le2 : lilBound σ n ≤ (1 + δ) * lilBound σ (k m) := hb_n_le.trans hb_km1_le
    have h_ratio_scale : 1 - ε / 2 ≤ (1 - δ) / (1 + δ) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + δ)]
      nlinarith [hδ_le_eps, hδ_le_half, hε]
    calc (1 - ε / 2) * lilBound σ n
        ≤ ((1 - δ) / (1 + δ)) * ((1 + δ) * lilBound σ (k m)) := by
          apply mul_le_mul h_ratio_scale hb_n_le2 (lilBound_pos hσ hn_ge3).le
          exact div_nonneg (by linarith) (by linarith)
      _ = (1 - δ) * lilBound σ (k m) := by field_simp [(by linarith : (1 + δ) ≠ 0)]
      _ ≤ X (k m) := hX_low
      _ ≤ M n := hX_le_M
  obtain ⟨N₁, hN₁⟩ := h_up
  obtain ⟨N₂, hN₂⟩ := h_dn
  refine ⟨max (max N₁ N₂) 3, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 3).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 3).trans hn)
  have hn3 : 3 ≤ n := (le_max_right _ 3).trans hn
  have hb_pos : 0 < lilBound σ n := lilBound_pos hσ hn3
  have hup := hN₁ n hn1
  have hdn := hN₂ n hn2
  rw [Real.dist_eq, abs_lt]
  have h1 : 1 - ε / 2 ≤ M n / lilBound σ n := (le_div_iff₀ hb_pos).mpr hdn
  have h2 : M n / lilBound σ n ≤ 1 + δ := (div_le_iff₀ hb_pos).mpr hup
  constructor <;> linarith [hδ_le_eps, hε]

end LILRunningMax

/-- Definition 1 (`def:twoway`): exact sign effect of adding a second role (`W_pitch < 0`
strictly lowers the score below `Z_alpha W_pos PA α`, `W_pitch = 0` leaves it equal, and
`W_pitch > 0` strictly raises it). -/
theorem Z_twoway_secondary_sign_effect {W_pos PA W_pitch BF α : ℝ}
    (hPA : 0 < PA) (hBF : 0 < BF) (hα : α < 1) :
    (W_pitch < 0 → Z_twoway W_pos PA W_pitch BF α < Z_alpha W_pos PA α) ∧
    (W_pitch = 0 → Z_twoway W_pos PA W_pitch BF α = Z_alpha W_pos PA α) ∧
    (0 < W_pitch → Z_alpha W_pos PA α < Z_twoway W_pos PA W_pitch BF α) := by
  have hs := Z_twoway_strictMono_right (PA := PA) hBF hα W_pos
  have h0 : Z_twoway W_pos PA 0 BF α = Z_alpha W_pos PA α :=
    twoway_single_role_right hPA hα
  refine ⟨fun hneg => ?_, fun heq => by rw [heq, h0], fun hpos => ?_⟩
  · calc Z_twoway W_pos PA W_pitch BF α < Z_twoway W_pos PA 0 BF α := hs hneg
      _ = Z_alpha W_pos PA α := h0
  · calc Z_alpha W_pos PA α = Z_twoway W_pos PA 0 BF α := h0.symm
      _ < Z_twoway W_pos PA W_pitch BF α := hs hpos

/-- Definition 1 (`def:twoway`): with floored exposures `max PA 1` and `max BF 1`,
a single-role player (`W_pitch = 0` or `W_pos = 0`) reduces to `Z_alpha_floored`. -/
theorem Z_twoway_floored_single_role {W₁ PA W₂ BF α : ℝ} (hα : α < 1) :
    Z_twoway W₁ (max PA 1) 0 (max BF 1) α = Z_alpha_floored W₁ PA α ∧
    Z_twoway 0 (max PA 1) W₂ (max BF 1) α = Z_alpha_floored W₂ BF α := by
  have hPA : 0 < max PA 1 := lt_of_lt_of_le zero_lt_one (le_max_right PA 1)
  have hBF : 0 < max BF 1 := lt_of_lt_of_le zero_lt_one (le_max_right BF 1)
  exact ⟨twoway_single_role_right hPA hα, twoway_single_role_left hBF hα⟩

/-- Appendix B (`app:twoway`): for `α ∈ (1/2, 1)` (`γ > 2`), `I_{α}` is everywhere `C^2` on `ℝ²`. -/
theorem I_twoway_contDiff_two {PA BF α : ℝ} (hhalf : 1 / 2 < α) (h1 : α < 1) :
    ContDiff ℝ 2 (fun w : ℝ × ℝ => I_twoway w.1 PA w.2 BF α) := by
  have hg2 : 2 < gamma α := by
    unfold gamma
    rw [lt_div_iff₀ (sub_pos.mpr h1)]
    linarith
  unfold I_twoway
  exact (((signedPow_contDiff_two_of_two_lt hg2).comp contDiff_fst).div_const _).add
    (((signedPow_contDiff_two_of_two_lt hg2).comp contDiff_snd).div_const _)

/-- Appendix B (`app:twoway`): symmetric opposite-sign formula at `α = 1/2` when
`W₁ < 0` and `0 ≤ W₂` (`Z₂ ≥ 0 > Z₁`). -/
theorem Z_twoway_half_opposite_sign_symm {W₁ N₁ W₂ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h1 : W₁ < 0) (h2 : 0 ≤ W₂) :
    let Z₁ := Z_alpha W₁ N₁ (1 / 2)
    let Z₂ := Z_alpha W₂ N₂ (1 / 2)
    Z_twoway W₁ N₁ W₂ N₂ (1 / 2) =
      Real.sign (Z₂ ^ 2 - Z₁ ^ 2) * Real.sqrt |Z₂ ^ 2 - Z₁ ^ 2| := by
  have hcomm : Z_twoway W₁ N₁ W₂ N₂ (1 / 2) = Z_twoway W₂ N₂ W₁ N₁ (1 / 2) := by
    unfold Z_twoway I_twoway; rw [add_comm]
  rw [hcomm]
  exact Z_twoway_half_opposite_sign hN₂ hN₁ h2 h1

/-- Appendix B (`app:twoway`): matching a positive `χ²_2` threshold `t > 0` forces the
calibrated `χ²_1` threshold `t_cal` to be strictly positive (`0 < t_cal`). -/
theorem chi2_two_sided_threshold_pos (v : ℝ≥0) (hv : v ≠ 0) {σ t t_cal : ℝ}
    (hσ : 0 < σ) (ht : 0 < t)
    (hmatch : (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t_cal ≤ p.1 ^ 2 / σ ^ 2} =
      (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}) :
    0 < t_cal := by
  by_contra hle
  have htcal_le : t_cal ≤ 0 := le_of_not_gt hle
  let μp : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 v)
  have hE1_univ : {p : ℝ × ℝ | t_cal ≤ p.1 ^ 2 / σ ^ 2} = Set.univ := by
    ext p; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact htcal_le.trans (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hμ_E1 : μp {p | t_cal ≤ p.1 ^ 2 / σ ^ 2} = 1 := by
    rw [hE1_univ, measure_univ]
  let E₂ : Set (ℝ × ℝ) := {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}
  let C : Set (ℝ × ℝ) := {p | (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2 < t}
  have hC_meas : MeasurableSet C :=
    measurableSet_lt
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).div_const _) measurable_const
  have hdisj : Disjoint E₂ C := Set.disjoint_left.mpr fun p h1 h2 => by
    dsimp [E₂, C] at h1 h2
    linarith
  have hunion : E₂ ∪ C = Set.univ := by
    ext p; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, E₂, C]
    exact le_or_gt t ((p.1 ^ 2 + p.2 ^ 2) / σ ^ 2)
  let r : ℝ := Real.sqrt (t / 2) * σ
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr (half_pos ht)) hσ
  let A : Set ℝ := Ioo (-r) r
  have hrect_sub : A ×ˢ A ⊆ C := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    have hx_sq : x ^ 2 < r ^ 2 := by
      have : |x| < r := abs_lt.mpr hx
      nlinarith [sq_abs x, abs_nonneg x, hr]
    have hy_sq : y ^ 2 < r ^ 2 := by
      have : |y| < r := abs_lt.mpr hy
      nlinarith [sq_abs y, abs_nonneg y, hr]
    have hr_sq : r ^ 2 = (t / 2) * σ ^ 2 := by
      dsimp [r]; rw [mul_pow, Real.sq_sqrt (half_pos ht).le]
    dsimp [C]
    rw [div_lt_iff₀ (sq_pos_of_pos hσ)]
    linarith
  have hvol_ac : volume ≪ gaussianReal 0 v := gaussianReal_absolutelyContinuous' 0 hv
  have hA_pos : 0 < gaussianReal 0 v A := by
    rw [pos_iff_ne_zero]
    intro h0
    have hv0 := hvol_ac h0
    have hvolA : ENNReal.ofReal (r - (-r)) = 0 := by
      rw [← Real.volume_Ioo (a := -r) (b := r)]
      exact hv0
    rw [ENNReal.ofReal_eq_zero] at hvolA
    linarith
  have hrect_pos : 0 < μp (A ×ˢ A) := by
    dsimp [μp]; rw [Measure.prod_prod]
    exact ENNReal.mul_pos hA_pos.ne' hA_pos.ne'
  have hC_pos : 0 < μp C := hrect_pos.trans_le (measure_mono hrect_sub)
  have hsum1 : μp E₂ + μp C = 1 := by
    rw [← measure_union hdisj hC_meas, hunion, measure_univ]
  have hE2_lt1 : μp E₂ < 1 := by
    rw [← hsum1]
    exact ENNReal.lt_add_right (measure_ne_top μp E₂) hC_pos.ne'
  have heq : μp E₂ = 1 := by rw [← hmatch, hμ_E1]
  exact hE2_lt1.ne heq

/-- Appendix B (`app:twoway`): unconditional ordering `z_1s < √t_2s < √t` for one-sided and
two-sided `χ²_1` calibration of a `χ²_2` tail at `t > 0` (`0 < t_2s` is deduced automatically). -/
theorem chi2_one_sided_calibration_shrinks_uncond (v : ℝ≥0) (hv : v ≠ 0) {σ t t_2s z_1s : ℝ}
    (hσ : 0 < σ) (ht : 0 < t)
    (hmatch_2s : (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t_2s ≤ p.1 ^ 2 / σ ^ 2} =
      (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2})
    (hmatch_1s : gaussianReal 0 v {z | z_1s * σ ≤ z} =
      (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}) :
    0 < t_2s ∧ z_1s < Real.sqrt t_2s ∧ Real.sqrt t_2s < Real.sqrt t := by
  have ht2s : 0 < t_2s := chi2_two_sided_threshold_pos v hv hσ ht hmatch_2s
  obtain ⟨_, h2⟩ := chi2_one_sided_calibration_shrinks v hv hσ ht hmatch_2s hmatch_1s
  exact ⟨ht2s, h2 ht2s⟩

/-- Proposition 4 (`prop:gamma`): bidirectional parameter equivalence `γ = 1 / (1 - α) ↔ α = 1 - 1 / γ`
for `α < 1` and `γ > 0`. -/
theorem prop_gamma_iff {α γ : ℝ} (hα : α < 1) (hγ : 0 < γ) :
    gamma α = γ ↔ α = 1 - 1 / γ := by
  unfold gamma
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.ne'
  have hγne : γ ≠ 0 := hγ.ne'
  constructor <;> intro h
  · rw [← h, one_div_one_div]; ring
  · rw [h]
    field_simp [h1α, hγne]
    ring

/-- Section 3.2 (`sec:target`): upper clipping boundary `1 ≤ 1 - β / κ ↔ β ≤ 0` when `κ > 0`. -/
theorem prop_target_forecast_clip_upper {κ β : ℝ} (hκ : 0 < κ) :
    1 ≤ 1 - β / κ ↔ β ≤ 0 := by
  constructor <;> intro h
  · have hnonpos : β / κ ≤ 0 := by linarith
    exact (div_nonpos_iff.mp hnonpos).elim (fun h1 => absurd hκ h1.2.not_gt) (fun h2 => h2.1)
  · have hnonpos : β / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hκ.le
    linarith

/-- Section 3.2 (`sec:target`): under conditional independence with `κ > 0`, ranking by
expected cumulative outcome `E[r_f N_f]` is strictly equivalent to ranking by `Z_{1 - β/κ}`. -/
theorem prop_target_forecast_indep_order_equiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r_f₁ N_f₁ r_f₂ N_f₂ : Ω → ℝ) {W₁ N₁ W₂ N₂ c₁ c₂ κ β : ℝ}
    (hW₁ : 0 < W₁) (hN₁ : 0 < N₁) (hW₂ : 0 < W₂) (hN₂ : 0 < N₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hκ : 0 < κ)
    (hindep₁ : IndepFun r_f₁ N_f₁ μ) (hr₁ : AEStronglyMeasurable r_f₁ μ) (hN₁m : AEStronglyMeasurable N_f₁ μ)
    (hr₁_mean : ∫ ω, r_f₁ ω ∂μ = c₁ * (W₁ / N₁) ^ κ) (hN₁_mean : ∫ ω, N_f₁ ω ∂μ = c₂ * N₁ ^ β)
    (hindep₂ : IndepFun r_f₂ N_f₂ μ) (hr₂ : AEStronglyMeasurable r_f₂ μ) (hN₂m : AEStronglyMeasurable N_f₂ μ)
    (hr₂_mean : ∫ ω, r_f₂ ω ∂μ = c₁ * (W₂ / N₂) ^ κ) (hN₂_mean : ∫ ω, N_f₂ ω ∂μ = c₂ * N₂ ^ β) :
    ∫ ω, r_f₁ ω * N_f₁ ω ∂μ < ∫ ω, r_f₂ ω * N_f₂ ω ∂μ ↔
      Z_alpha W₁ N₁ (1 - β / κ) < Z_alpha W₂ N₂ (1 - β / κ) := by
  have he1 : ∫ ω, r_f₁ ω * N_f₁ ω ∂μ = (c₁ * c₂) * (W₁ / N₁) ^ κ * N₁ ^ β := by
    rw [(prop_target_forecast_indep_expectation r_f₁ N_f₁ hW₁ hN₁ hc₁ hc₂
      hindep₁ hr₁ hN₁m hr₁_mean hN₁_mean).1]
    ring
  have he2 : ∫ ω, r_f₂ ω * N_f₂ ω ∂μ = (c₁ * c₂) * (W₂ / N₂) ^ κ * N₂ ^ β := by
    rw [(prop_target_forecast_indep_expectation r_f₂ N_f₂ hW₂ hN₂ hc₁ hc₂
      hindep₂ hr₂ hN₂m hr₂_mean hN₂_mean).1]
    ring
  rw [he1, he2]
  exact prop_target_order_equiv (mul_pos hc₁ hc₂) hκ hW₁ hN₁ hW₂ hN₂

/-- Appendix A (`app:benchmarks`, L879): a negative exponent `α < 0` rewards exposure even
more than career `WAR` (`α = 0`): for `0 < W₁ ≤ W₂` and `0 < N₁ < N₂`, `Z_α(W₁, N₁) < Z_α(W₂, N₂)`. -/
theorem z_alpha_neg_alpha_rewards_exposure {W₁ N₁ W₂ N₂ α : ℝ}
    (hα : α < 0) (hW₁ : 0 < W₁) (hWle : W₁ ≤ W₂) (hN₁ : 0 < N₁) (hNlt : N₁ < N₂) :
    Z_alpha W₁ N₁ α < Z_alpha W₂ N₂ α := by
  unfold Z_alpha
  have hN₂ : 0 < N₂ := hN₁.trans hNlt
  have hW₂ : 0 < W₂ := lt_of_lt_of_le hW₁ hWle
  have hpos_exp : 0 < -α := neg_pos.mpr hα
  have hpow_lt : N₁ ^ (-α) < N₂ ^ (-α) := Real.rpow_lt_rpow hN₁.le hNlt hpos_exp
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hN₁.le, ← Real.rpow_neg hN₂.le]
  exact mul_lt_mul' hWle hpow_lt (Real.rpow_pos_of_pos hN₁ _).le hW₂

/-- Appendix C (`app:null`, L1008): when `0 ≤ r₀ < r̄` and `0 ≤ α < 1`, the marginal-rate
threshold `(1 - α) r₀ + α r̄` lies in `[r₀, r̄)` and the effective exponent `α_eff` lies in `[α, 1)`. -/
theorem prop_null_threshold_and_alpha_eff_bounds {r_bar r₀ α : ℝ}
    (hr : 0 < r_bar) (hr₀_nn : 0 ≤ r₀) (hr₀_lt : r₀ < r_bar) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    r₀ ≤ (1 - α) * r₀ + α * r_bar ∧ (1 - α) * r₀ + α * r_bar < r_bar ∧
    α ≤ α + (1 - α) * (r₀ / r_bar) ∧ α + (1 - α) * (r₀ / r_bar) < 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hdiff_pos : 0 < r_bar - r₀ := sub_pos.mpr hr₀_lt
  have hratio_nn : 0 ≤ r₀ / r_bar := div_nonneg hr₀_nn hr.le
  have hratio_lt : r₀ / r_bar < 1 := (div_lt_one hr).mpr hr₀_lt
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · linarith [mul_nonneg h1α.le hratio_nn]
  · nlinarith

/-- Sections 3.3, 4, 6, & Appendix H: remaining numerical brackets cited in the paper:
- `2^1.17 ∈ (2.25, 2.26)` and `2^1.30 ∈ (2.46, 2.47)` (Sec. 4, `2^{1.17}` to `2^{1.30}` ≈ `2.25–2.5`);
- `1 / 0.065 ∈ (15.38, 15.39)` (Sec. 3.3, `Z_WAR = 1.00` is ≈ `15` standard errors above replacement);
- `0.062 √650 ∈ (1.58, 1.59)` and `0.066 √650 ∈ (1.68, 1.69)` (Sec. 3.3, `1.6–1.7 WAR` per 650 events);
- `0.05 / 2683^0.2 ∈ (0.0102, 0.0104)` and `0.05 / 29565^0.2 ∈ (0.0063, 0.0065)` (Sec. 6, `0.006–0.010`);
- pairwise rounding tolerance ratio `0.10 / (0.10 / 5000^0.2) ∈ (5.4, 5.6)` and
  `0.10 / (0.10 / 30000^0.2) ∈ (7.8, 7.9)` (App. H, `5` to `8` times the pairwise rounding bound);
- `2.667 / 2.294 ∈ (1.16, 1.17)` (App. H, leverage ratio ≈ `1.16`);
- `590 / 410 ∈ (1.43, 1.44)` (Remark 4, league bWAR pool ratio ≈ `1.44`). -/
theorem paper_pennant_and_uncertainty_extra_bounds :
    ((225 / 100 : ℝ) < (2 : ℝ) ^ (117 / 100 : ℝ) ∧ (2 : ℝ) ^ (117 / 100 : ℝ) < (226 / 100 : ℝ)) ∧
    ((246 / 100 : ℝ) < (2 : ℝ) ^ (13 / 10 : ℝ) ∧ (2 : ℝ) ^ (13 / 10 : ℝ) < (247 / 100 : ℝ)) ∧
    ((1538 / 100 : ℝ) < (1 : ℝ) / (65 / 1000 : ℝ) ∧ (1 : ℝ) / (65 / 1000 : ℝ) < (1539 / 100 : ℝ)) ∧
    ((158 / 100 : ℝ) < (62 / 1000 : ℝ) * Real.sqrt 650 ∧
      (62 / 1000 : ℝ) * Real.sqrt 650 < (159 / 100 : ℝ)) ∧
    ((168 / 100 : ℝ) < (66 / 1000 : ℝ) * Real.sqrt 650 ∧
      (66 / 1000 : ℝ) * Real.sqrt 650 < (169 / 100 : ℝ)) ∧
    ((102 / 10000 : ℝ) < (5 / 100 : ℝ) / (2683 : ℝ) ^ (1 / 5 : ℝ) ∧
      (5 / 100 : ℝ) / (2683 : ℝ) ^ (1 / 5 : ℝ) < (104 / 10000 : ℝ)) ∧
    ((63 / 10000 : ℝ) < (5 / 100 : ℝ) / (29565 : ℝ) ^ (1 / 5 : ℝ) ∧
      (5 / 100 : ℝ) / (29565 : ℝ) ^ (1 / 5 : ℝ) < (65 / 10000 : ℝ)) ∧
    ((545 / 100 : ℝ) < (1 / 10 : ℝ) / ((1 / 10 : ℝ) / (5000 : ℝ) ^ (1 / 5 : ℝ)) ∧
      (1 / 10 : ℝ) / ((1 / 10 : ℝ) / (5000 : ℝ) ^ (1 / 5 : ℝ)) < (55 / 10 : ℝ)) ∧
    ((785 / 100 : ℝ) < (1 / 10 : ℝ) / ((1 / 10 : ℝ) / (30000 : ℝ) ^ (1 / 5 : ℝ)) ∧
      (1 / 10 : ℝ) / ((1 / 10 : ℝ) / (30000 : ℝ) ^ (1 / 5 : ℝ)) < (79 / 10 : ℝ)) ∧
    ((116 / 100 : ℝ) < (2667 / 1000 : ℝ) / (2294 / 1000 : ℝ) ∧
      (2667 / 1000 : ℝ) / (2294 / 1000 : ℝ) < (117 / 100 : ℝ)) ∧
    ((143 / 100 : ℝ) < (590 : ℝ) / 410 ∧ (590 : ℝ) / 410 < (144 / 100 : ℝ)) := by
  have h117_lo : (225 / 100 : ℝ) < (2 : ℝ) ^ (((117 : ℕ) : ℝ) / (100 : ℕ)) :=
    lt_rpow_div_nat 117 100 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h117_hi : (2 : ℝ) ^ (((117 : ℕ) : ℝ) / (100 : ℕ)) < (226 / 100 : ℝ) :=
    rpow_div_nat_lt 117 100 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h130_lo : (246 / 100 : ℝ) < (2 : ℝ) ^ (((13 : ℕ) : ℝ) / (10 : ℕ)) :=
    lt_rpow_div_nat 13 10 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h130_hi : (2 : ℝ) ^ (((13 : ℕ) : ℝ) / (10 : ℕ)) < (247 / 100 : ℝ) :=
    rpow_div_nat_lt 13 10 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h650_lo : (15800 / 620 : ℝ) < Real.sqrt 650 := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((15800 / 620 : ℝ) ^ 2) < 650)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have h650_hi : Real.sqrt 650 < (15900 / 620 : ℝ) := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (650 : ℝ) < (15900 / 620 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have h650_lo2 : (16800 / 660 : ℝ) < Real.sqrt 650 := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((16800 / 660 : ℝ) ^ 2) < 650)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have h650_hi2 : Real.sqrt 650 < (16900 / 660 : ℝ) := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (650 : ℝ) < (16900 / 660 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have h2683_lo : (500 / 104 : ℝ) < (2683 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) :=
    lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h2683_hi : (2683 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) < (500 / 102 : ℝ) :=
    rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h29565_lo : (500 / 65 : ℝ) < (29565 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) :=
    lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h29565_hi : (29565 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) < (500 / 63 : ℝ) :=
    rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h5k_lo : (545 / 100 : ℝ) < (5000 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) :=
    lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h5k_hi : (5000 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) < (55 / 10 : ℝ) :=
    rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h30k_lo : (785 / 100 : ℝ) < (30000 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) :=
    lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h30k_hi : (30000 : ℝ) ^ (((1 : ℕ) : ℝ) / (5 : ℕ)) < (79 / 10 : ℝ) :=
    rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h2683_pos : 0 < (2683 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h29565_pos : 0 < (29565 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h5k_eq : (1 / 10 : ℝ) / ((1 / 10 : ℝ) / (5000 : ℝ) ^ (1 / 5 : ℝ)) = (5000 : ℝ) ^ (1 / 5 : ℝ) := by
    have hne : (5000 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hne]
  have h30k_eq : (1 / 10 : ℝ) / ((1 / 10 : ℝ) / (30000 : ℝ) ^ (1 / 5 : ℝ)) = (30000 : ℝ) ^ (1 / 5 : ℝ) := by
    have hne : (30000 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hne]
  norm_num at h2683_lo h2683_hi h29565_lo h29565_hi
  rw [show (((117 : ℕ) : ℝ) / (100 : ℕ)) = 117 / 100 by norm_num] at h117_lo h117_hi
  rw [show (((13 : ℕ) : ℝ) / (10 : ℕ)) = 13 / 10 by norm_num] at h130_lo h130_hi
  rw [show (((1 : ℕ) : ℝ) / (5 : ℕ)) = 1 / 5 by norm_num] at h5k_lo h5k_hi h30k_lo h30k_hi
  refine ⟨⟨h117_lo, h117_hi⟩, ⟨h130_lo, h130_hi⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨(lt_div_iff₀ h2683_pos).mpr (by linarith), (div_lt_iff₀ h2683_pos).mpr (by linarith)⟩,
    ⟨(lt_div_iff₀ h29565_pos).mpr (by linarith), (div_lt_iff₀ h29565_pos).mpr (by linarith)⟩,
    ⟨by rw [h5k_eq]; exact h5k_lo, by rw [h5k_eq]; exact h5k_hi⟩,
    ⟨by rw [h30k_eq]; exact h30k_lo, by rw [h30k_eq]; exact h30k_hi⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### 15.15 Worked Instances of Proposition 1 (Remark 2 and Section 6.4) -/

/-- Lower bracket for the finite-block threshold factor `((1 + x)^(1/q) - 1) / x`. -/
private lemma block_factor_gt {x l : ℝ} (q : ℕ) (hq : 0 < q) (hx : 0 < x) (hl : 0 ≤ l)
    (h : (1 + l * x) ^ q < 1 + x) :
    l < ((1 + x) ^ (((1 : ℕ) : ℝ) / (q : ℝ)) - 1) / x := by
  have hr := lt_rpow_div_nat 1 q (by positivity : (0 : ℝ) ≤ 1 + l * x)
    (by positivity : (0 : ℝ) ≤ 1 + x) hq (by simpa using h)
  rw [lt_div_iff₀ hx]
  linarith

/-- Upper bracket for the finite-block threshold factor `((1 + x)^(1/q) - 1) / x`. -/
private lemma block_factor_lt {x u : ℝ} (q : ℕ) (hq : 0 < q) (hx : 0 < x) (hu : 0 ≤ u)
    (h : 1 + x < (1 + u * x) ^ q) :
    ((1 + x) ^ (((1 : ℕ) : ℝ) / (q : ℝ)) - 1) / x < u := by
  have hr := rpow_div_nat_lt 1 q (by positivity : (0 : ℝ) ≤ 1 + x)
    (by positivity : (0 : ℝ) ≤ 1 + u * x) hq (by simpa using h)
  rw [div_lt_iff₀ hx]
  linarith

/-- Remark 2 (`rem:envelope`) and Section 6.4 (`sec:twoway_empirical`): the worked instances of
Proposition 1's finite-block threshold `((1 + ΔN/N)^α - 1)/(ΔN/N)` used in the paper.

* Pujols (end of 2012: `91.4 WAR` in `8,103 PA`; then `9.9 WAR` in `4,938 PA`): the threshold
  factor is `0.441` (in `(0.4405, 0.4415)`) at `α = 1/2` and `0.164` (in `(0.1635, 0.1645)`) at
  `α = 1/5`, so the block lowers `Z_{1/2}` and raises `Z_{1/5}`.
* Ruth pooling (`162.3 WAR` in `10,628 PA` plus `20.4 WAR` in `4,896 BF`): the pooling threshold
  is `17.1%` (in `(0.1705, 0.1715)`) at `α = 1/5` and `45.3%` (in `(0.4525, 0.4535)`) at
  `α = 1/2`; his pitching rate is `27.3%` (in `(0.2725, 0.2735)`) of his batting rate, so pooled
  exposure raises his score at `α = 1/5` and lowers it at `α = 1/2`. -/
theorem paper_prop_alpha_worked_examples :
    -- Pujols, Remark 2
    ((4405 / 10000 : ℝ) < ((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103) ∧
      ((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103) < (4415 / 10000 : ℝ)) ∧
    ((1635 / 10000 : ℝ) < ((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103) ∧
      ((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103) < (1645 / 10000 : ℝ)) ∧
    Z_alpha ((914 / 10 : ℝ) + 99 / 10) (8103 + 4938) (1 / 2) < Z_alpha (914 / 10 : ℝ) 8103 (1 / 2) ∧
    Z_alpha (914 / 10 : ℝ) 8103 (1 / 5) < Z_alpha ((914 / 10 : ℝ) + 99 / 10) (8103 + 4938) (1 / 5) ∧
    -- Ruth pooling, Section 6.4
    ((1705 / 10000 : ℝ) < ((1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) - 1) / ((4896 : ℝ) / 10628) ∧
      ((1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) - 1) / ((4896 : ℝ) / 10628) < (1715 / 10000 : ℝ)) ∧
    ((4525 / 10000 : ℝ) < ((1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) - 1) / ((4896 : ℝ) / 10628) ∧
      ((1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) - 1) / ((4896 : ℝ) / 10628) < (4535 / 10000 : ℝ)) ∧
    ((2725 / 10000 : ℝ) < ((204 / 10 : ℝ) / 4896) / ((1623 / 10 : ℝ) / 10628) ∧
      ((204 / 10 : ℝ) / 4896) / ((1623 / 10 : ℝ) / 10628) < (2735 / 10000 : ℝ)) ∧
    Z_alpha (1623 / 10 : ℝ) 10628 (1 / 5) < Z_pool (1623 / 10 : ℝ) 10628 (204 / 10) 4896 (1 / 5) ∧
    Z_pool (1623 / 10 : ℝ) 10628 (204 / 10) 4896 (1 / 2) < Z_alpha (1623 / 10 : ℝ) 10628 (1 / 2) := by
  have h2 : (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have h5 : (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have hxP : (0 : ℝ) < (4938 : ℝ) / 8103 := by norm_num
  have hxR : (0 : ℝ) < (4896 : ℝ) / 10628 := by norm_num
  -- threshold brackets
  have pL2 := block_factor_gt (l := 4405 / 10000) 2 (by omega) hxP (by norm_num) (by norm_num)
  have pU2 := block_factor_lt (u := 4415 / 10000) 2 (by omega) hxP (by norm_num) (by norm_num)
  have pL5 := block_factor_gt (l := 1635 / 10000) 5 (by omega) hxP (by norm_num) (by norm_num)
  have pU5 := block_factor_lt (u := 1645 / 10000) 5 (by omega) hxP (by norm_num) (by norm_num)
  have rL5 := block_factor_gt (l := 1705 / 10000) 5 (by omega) hxR (by norm_num) (by norm_num)
  have rU5 := block_factor_lt (u := 1715 / 10000) 5 (by omega) hxR (by norm_num) (by norm_num)
  have rL2 := block_factor_gt (l := 4525 / 10000) 2 (by omega) hxR (by norm_num) (by norm_num)
  have rU2 := block_factor_lt (u := 4535 / 10000) 2 (by omega) hxR (by norm_num) (by norm_num)
  rw [← h2] at pL2 pU2 rL2 rU2
  rw [← h5] at pL5 pU5 rL5 rU5
  have hrate : (0 : ℝ) < (914 / 10 : ℝ) / 8103 := by norm_num
  have hrateR : (0 : ℝ) < (1623 / 10 : ℝ) / 10628 := by norm_num
  -- Pujols: the block lowers `Z_{1/2}` and raises `Z_{1/5}` (Proposition 1, discrete form)
  have hP2 : Z_alpha ((914 / 10 : ℝ) + 99 / 10) (8103 + 4938) (1 / 2) <
      Z_alpha (914 / 10 : ℝ) 8103 (1 / 2) := by
    rw [prop_alpha_discrete_lt_iff (by norm_num) (by norm_num)]
    have := mul_lt_mul_of_pos_right pL2 hrate
    have hlin : (99 / 10 : ℝ) / 4938 < (4405 / 10000 : ℝ) * ((914 / 10 : ℝ) / 8103) := by
      norm_num
    linarith
  have hP5 : Z_alpha (914 / 10 : ℝ) 8103 (1 / 5) <
      Z_alpha ((914 / 10 : ℝ) + 99 / 10) (8103 + 4938) (1 / 5) := by
    have := (prop_alpha_discrete_iff (W := (914 / 10 : ℝ)) (ΔW := 99 / 10)
      (α := 1 / 5) (by norm_num : (0 : ℝ) < 8103) (by norm_num : (0 : ℝ) < 4938)).mpr
    apply this
    have hm := mul_lt_mul_of_pos_right pU5 hrate
    have hlin : (1645 / 10000 : ℝ) * ((914 / 10 : ℝ) / 8103) < (99 / 10 : ℝ) / 4938 := by
      norm_num
    show (99 / 10 : ℝ) / 4938 > _
    linarith
  -- Ruth: pooled exposure raises `Z_{1/5}` and lowers `Z_{1/2}`
  have hpool : ∀ α : ℝ, Z_pool (1623 / 10 : ℝ) 10628 (204 / 10) 4896 α =
      Z_alpha ((1623 / 10 : ℝ) + 204 / 10) (10628 + 4896) α := fun _ => rfl
  have hR5 : Z_alpha (1623 / 10 : ℝ) 10628 (1 / 5) <
      Z_pool (1623 / 10 : ℝ) 10628 (204 / 10) 4896 (1 / 5) := by
    rw [hpool]
    have := (prop_alpha_discrete_iff (W := (1623 / 10 : ℝ)) (ΔW := 204 / 10)
      (α := 1 / 5) (by norm_num : (0 : ℝ) < 10628) (by norm_num : (0 : ℝ) < 4896)).mpr
    apply this
    have hm := mul_lt_mul_of_pos_right rU5 hrateR
    have hlin : (1715 / 10000 : ℝ) * ((1623 / 10 : ℝ) / 10628) < (204 / 10 : ℝ) / 4896 := by
      norm_num
    show (204 / 10 : ℝ) / 4896 > _
    linarith
  have hR2 : Z_pool (1623 / 10 : ℝ) 10628 (204 / 10) 4896 (1 / 2) <
      Z_alpha (1623 / 10 : ℝ) 10628 (1 / 2) := by
    rw [hpool, prop_alpha_discrete_lt_iff (by norm_num) (by norm_num)]
    have hm := mul_lt_mul_of_pos_right rL2 hrateR
    have hlin : (204 / 10 : ℝ) / 4896 < (4525 / 10000 : ℝ) * ((1623 / 10 : ℝ) / 10628) := by
      norm_num
    linarith
  exact ⟨⟨pL2, pU2⟩, ⟨pL5, pU5⟩, hP2, hP5, ⟨rL5, rU5⟩, ⟨rL2, rU2⟩,
    ⟨by norm_num, by norm_num⟩, hR5, hR2⟩

/-! ### 15.16 Endpoint Specializations, Non-Positive/Pitching-Axis Two-Way Completions, and Worked Examples -/

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): at `α = 0` (career WAR), any discrete block with
positive marginal rate strictly raises `Z_0`. -/
theorem prop_alpha_discrete_zero_iff {W N ΔW ΔN : ℝ} (hN : 0 < N) (hΔN : 0 < ΔN) :
    Z_alpha (W + ΔW) (N + ΔN) 0 > Z_alpha W N 0 ↔ ΔW / ΔN > 0 := by
  have h := prop_alpha_discrete_iff (W := W) (N := N) (ΔW := ΔW) (ΔN := ΔN) (α := 0) hN hΔN
  simpa using h

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): at `α = 1` (pure WAR rate), a discrete block
strictly raises `Z_1` if and only if its marginal rate exceeds the career rate `W / N`. -/
theorem prop_alpha_discrete_one_iff {W N ΔW ΔN : ℝ} (hN : 0 < N) (hΔN : 0 < ΔN) :
    Z_alpha (W + ΔW) (N + ΔN) 1 > Z_alpha W N 1 ↔ ΔW / ΔN > W / N := by
  have h := prop_alpha_discrete_iff (W := W) (N := N) (ΔW := ΔW) (ΔN := ΔN) (α := 1) hN hΔN
  have hfac : ((1 + ΔN / N) ^ (1 : ℝ) - 1) / (ΔN / N) = 1 := by
    rw [Real.rpow_one]
    have hne : ΔN / N ≠ 0 := (div_pos hΔN hN).ne'
    field_simp [hne]
    ring
  rw [hfac, one_mul] at h
  exact h

/-- Proposition 6 (`prop:null`, Appendix C): discrete-block counterpart against a null rate `r₀`.
Adding `(ΔW, ΔN)` raises `Z_{α,r₀}` iff `r_marg - r₀` exceeds the Proposition 1 finite-block
threshold applied to the excess rate `W / N - r₀`. -/
theorem prop_null_discrete_iff {W N ΔW ΔN r₀ α : ℝ} (hN : 0 < N) (hΔN : 0 < ΔN) :
    Z_null (W + ΔW) (N + ΔN) r₀ α > Z_null W N r₀ α ↔
      ΔW / ΔN - r₀ > (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N - r₀) := by
  have hleft : Z_null (W + ΔW) (N + ΔN) r₀ α =
      Z_alpha ((W - r₀ * N) + (ΔW - r₀ * ΔN)) (N + ΔN) α := by
    unfold Z_null Z_alpha
    ring_nf
  have hright : Z_null W N r₀ α = Z_alpha (W - r₀ * N) N α := rfl
  have hrate_blk : (ΔW - r₀ * ΔN) / ΔN = ΔW / ΔN - r₀ := by
    field_simp [hΔN.ne']
  have hrate_car : (W - r₀ * N) / N = W / N - r₀ := by
    field_simp [hN.ne']
  rw [hleft, hright, prop_alpha_discrete_iff hN hΔN, hrate_blk, hrate_car]

/-- Definition 1 (`def:twoway`, Sec. 3.5): when both coordinates are non-positive (`W₁, W₂ ≤ 0`)
and `α < 1`, `Z_{α,2D} = -((|Z₁|^γ + |Z₂|^γ)^(1/γ))`. -/
theorem Z_twoway_both_nonpos {W₁ N₁ W₂ N₂ α : ℝ}
    (h1 : W₁ ≤ 0) (h2 : W₂ ≤ 0) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hα : α < 1) :
    Z_twoway W₁ N₁ W₂ N₂ α =
      -((|Z_alpha W₁ N₁ α| ^ gamma α + |Z_alpha W₂ N₂ α| ^ gamma α) ^ (1 / gamma α)) := by
  have hpos := Z_twoway_both_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2) hN₁ hN₂ hα
  have hodd := Z_twoway_odd_symm W₁ N₁ W₂ N₂ α
  have hz1 : Z_alpha (-W₁) N₁ α = |Z_alpha W₁ N₁ α| := by
    unfold Z_alpha
    have hN1α : 0 < N₁ ^ α := Real.rpow_pos_of_pos hN₁ α
    rw [abs_div, abs_of_pos hN1α, abs_of_nonpos h1, neg_div]
  have hz2 : Z_alpha (-W₂) N₂ α = |Z_alpha W₂ N₂ α| := by
    unfold Z_alpha
    have hN2α : 0 < N₂ ^ α := Real.rpow_pos_of_pos hN₂ α
    rw [abs_div, abs_of_pos hN2α, abs_of_nonpos h2, neg_div]
  rw [hodd, hz1, hz2] at hpos
  linarith

/-- Appendix B (`app:twoway`): away from both coordinate axes (`W_pos ≠ 0`, `W_pitch ≠ 0`) and
away from the cancellation locus (`I_twoway ≠ 0`), `Z_{α,2D}` is `C^∞` for every `α < 1`. -/
theorem Z_twoway_contDiffAt_of_coords_ne_zero {W_pos PA W_pitch BF α : ℝ}
    (hW₁ : W_pos ≠ 0) (hW₂ : W_pitch ≠ 0) (hI : I_twoway W_pos PA W_pitch BF α ≠ 0) :
    ContDiffAt ℝ ⊤ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (W_pos, W_pitch) := by
  have hI_cd : ContDiffAt ℝ ⊤ (fun w : ℝ × ℝ => I_twoway w.1 PA w.2 BF α) (W_pos, W_pitch) := by
    unfold I_twoway
    have h1 := ((signedPow_contDiffAt_of_ne_zero (p := gamma α) (n := (⊤ : WithTop ℕ∞)) hW₁).comp
      (W_pos, W_pitch) contDiffAt_fst).div_const (PA ^ (gamma α - 1))
    have h2 := ((signedPow_contDiffAt_of_ne_zero (p := gamma α) (n := (⊤ : WithTop ℕ∞)) hW₂).comp
      (W_pos, W_pitch) contDiffAt_snd).div_const (BF ^ (gamma α - 1))
    exact h1.add h2
  exact (signedPow_contDiffAt_of_ne_zero hI).comp (W_pos, W_pitch) hI_cd

private lemma I_twoway_swap (W_pos PA BF α : ℝ) :
    (fun t => I_twoway W_pos PA t BF α) = fun t => I_twoway t BF W_pos PA α := by
  ext t; unfold I_twoway; exact add_comm _ _

/-- Appendix B (`app:twoway`): second-coordinate (`W_pitch`) counterpart of `I_{α,k}` second-derivative
divergence for `α ∈ (0, 1/2)`. -/
theorem I_twoway_second_deriv_diverges_W2 {W_pos PA BF α : ℝ}
    (h0 : 0 < α) (hhalf : α < 1 / 2) (hBF : 0 < BF) :
    Tendsto (fun w : ℝ => |deriv (deriv (fun t => I_twoway W_pos PA t BF α)) w|)
      (𝓝[≠] 0) atTop := by
  rw [I_twoway_swap W_pos PA BF α]
  exact I_twoway_second_deriv_diverges h0 hhalf hBF

/-- Appendix B (`app:twoway`): second-coordinate (`W_pitch`) counterpart of the `4 / BF` jump
discontinuity in the second derivative of `I_{1/2,k}` at `W_pitch = 0`. -/
theorem I_twoway_second_deriv_jump_at_half_W2 {W_pos PA BF : ℝ} (hBF : 0 < BF) :
    (∀ w : ℝ, 0 < w → deriv (deriv (fun t => I_twoway W_pos PA t BF (1 / 2))) w = 2 / BF) ∧
    (∀ w : ℝ, w < 0 → deriv (deriv (fun t => I_twoway W_pos PA t BF (1 / 2))) w = -(2 / BF)) ∧
    2 / BF - (-(2 / BF)) = 4 / BF ∧ 0 < 4 / BF := by
  rw [I_twoway_swap W_pos PA BF (1 / 2)]
  exact I_twoway_second_deriv_jump_at_half hBF

/-- Appendix B (`app:twoway`): second-coordinate (`W_pitch`) counterpart showing the second
derivative of `I_{α,k}` at `W_pitch = 0` exists and equals `0` for `α ∈ (1/2, 1)`. -/
theorem I_twoway_second_deriv_at_zero_of_half_lt_W2 {W_pos PA BF α : ℝ}
    (hhalf : 1 / 2 < α) (h1 : α < 1) :
    HasDerivAt (deriv (fun t => I_twoway W_pos PA t BF α)) 0 0 := by
  rw [I_twoway_swap W_pos PA BF α]
  exact I_twoway_second_deriv_at_zero_of_half_lt hhalf h1

private lemma z_half_gt {W N l : ℝ} (hW : 0 < W) (hN : 0 < N) (hl : 0 < l)
    (h : l ^ 2 * N < W ^ 2) : l < Z_alpha W N (1 / 2) := by
  unfold Z_alpha
  rw [← Real.sqrt_eq_rpow, lt_div_iff₀ (Real.sqrt_pos.mpr hN)]
  have hlt := Real.sqrt_lt_sqrt (by positivity) h
  rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le, Real.sqrt_sq hW.le] at hlt
  exact hlt

private lemma z_half_lt {W N u : ℝ} (hW : 0 < W) (hN : 0 < N) (hu : 0 < u)
    (h : W ^ 2 < u ^ 2 * N) : Z_alpha W N (1 / 2) < u := by
  unfold Z_alpha
  rw [← Real.sqrt_eq_rpow, div_lt_iff₀ (Real.sqrt_pos.mpr hN)]
  have hlt := Real.sqrt_lt_sqrt (by positivity) h
  rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, Real.sqrt_sq hW.le] at hlt
  exact hlt

private lemma z_fifth_gt {W N l : ℝ} (hW : 0 < W) (hN : 0 < N) (hl : 0 < l)
    (h : l ^ 5 * N < W ^ 5) : l < Z_alpha W N (1 / 5) := by
  unfold Z_alpha
  rw [show (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
  have hdiv : N < (W / l) ^ 5 := by
    rw [div_pow, lt_div_iff₀ (pow_pos hl 5)]
    linarith
  have hpow := rpow_div_nat_lt (a := N) (b := W / l) 1 5 hN.le (div_nonneg hW.le hl.le)
    (by omega) (by simpa using hdiv)
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hN _)]
  have hmul := (lt_div_iff₀ hl).mp hpow
  linarith

private lemma z_fifth_lt {W N u : ℝ} (hW : 0 < W) (hN : 0 < N) (hu : 0 < u)
    (h : W ^ 5 < u ^ 5 * N) : Z_alpha W N (1 / 5) < u := by
  unfold Z_alpha
  rw [show (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
  have hdiv : (W / u) ^ 5 < N := by
    rw [div_pow, div_lt_iff₀ (pow_pos hu 5)]
    linarith
  have hpow := lt_rpow_div_nat (a := W / u) (b := N) 1 5 (div_nonneg hW.le hu.le) hN.le
    (by omega) (by simpa using hdiv)
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hN _)]
  have hmul := (div_lt_iff₀ hu).mp hpow
  linarith

/-- Worked mathematical and numerical examples in `zwar_paper.tex` (Remarks 1–2 & Sections 6.1, 6.3):
* Remarks 1 & 2 (`rem:waa`, `rem:envelope`): Pujols career rate `7.33`, continuous thresholds
  `3.7` / `1.5`, marginal rate `1.30`, finite-block thresholds `3.23` / `1.20`, and `Z_{1/2}`, `Z_{1/5}`
  scores (`1.015 → 0.887`, `15.11 → 15.22`);
* Section 6.1 (`sec:hitters`): Ted Williams `+2,000 PA` constant-rate extension (`+20%`, `+16%`, `+10%`);
* Section 6.3 (`sec:relievers`): `4^(1 - 1/2) = 2` (twice the starter rate at `α = 1/2`). -/
theorem paper_pujols_williams_worked_examples :
    -- Pujols (Remarks 1 & 2)
    ((733 / 100 : ℝ) < (914 / 10 : ℝ) / 8103 * 650 ∧
      (914 / 10 : ℝ) / 8103 * 650 < (7335 / 1000 : ℝ)) ∧
    ((3665 / 1000 : ℝ) < (1 / 2 : ℝ) * ((914 / 10 : ℝ) / 8103 * 650) ∧
      (1 / 2 : ℝ) * ((914 / 10 : ℝ) / 8103 * 650) < (367 / 100 : ℝ)) ∧
    ((1465 / 1000 : ℝ) < (1 / 5 : ℝ) * ((914 / 10 : ℝ) / 8103 * 650) ∧
      (1 / 5 : ℝ) * ((914 / 10 : ℝ) / 8103 * 650) < (147 / 100 : ℝ)) ∧
    ((130 / 100 : ℝ) < (99 / 10 : ℝ) / 4938 * 650 ∧
      (99 / 10 : ℝ) / 4938 * 650 < (1305 / 1000 : ℝ)) ∧
    ((323 / 100 : ℝ) < (((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103)) *
        ((914 / 10 : ℝ) / 8103 * 650) ∧
      (((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103)) *
        ((914 / 10 : ℝ) / 8103 * 650) < (3235 / 1000 : ℝ)) ∧
    ((120 / 100 : ℝ) < (((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103)) *
        ((914 / 10 : ℝ) / 8103 * 650) ∧
      (((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103)) *
        ((914 / 10 : ℝ) / 8103 * 650) < (1205 / 1000 : ℝ)) ∧
    ((1015 / 1000 : ℝ) < Z_alpha (914 / 10 : ℝ) 8103 (1 / 2) ∧
      Z_alpha (914 / 10 : ℝ) 8103 (1 / 2) < (10155 / 10000 : ℝ)) ∧
    ((8865 / 10000 : ℝ) < Z_alpha (1013 / 10 : ℝ) 13041 (1 / 2) ∧
      Z_alpha (1013 / 10 : ℝ) 13041 (1 / 2) < (8875 / 10000 : ℝ)) ∧
    ((15105 / 1000 : ℝ) < Z_alpha (914 / 10 : ℝ) 8103 (1 / 5) ∧
      Z_alpha (914 / 10 : ℝ) 8103 (1 / 5) < (15115 / 1000 : ℝ)) ∧
    ((15215 / 1000 : ℝ) < Z_alpha (1013 / 10 : ℝ) 13041 (1 / 5) ∧
      Z_alpha (1013 / 10 : ℝ) 13041 (1 / 5) < (15225 / 1000 : ℝ)) ∧
    -- Ted Williams +2,000 PA (Sec. 6.1)
    ((20 / 100 : ℝ) < (1 + (2000 : ℝ) / 9792) ^ (1 - (0 : ℝ)) - 1 ∧
      (1 + (2000 : ℝ) / 9792) ^ (1 - (0 : ℝ)) - 1 < (205 / 1000 : ℝ)) ∧
    ((160 / 1000 : ℝ) < (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 5 : ℝ)) - 1 ∧
      (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 5 : ℝ)) - 1 < (161 / 1000 : ℝ)) ∧
    ((97 / 1000 : ℝ) < (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 2 : ℝ)) - 1 ∧
      (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 2 : ℝ)) - 1 < (98 / 1000 : ℝ)) ∧
    -- Reliever multiple at α = 1/2 (Sec. 6.3)
    ((4 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 2) := by
  have hrbar_lo : (73315 / 10000 : ℝ) < (914 / 10 : ℝ) / 8103 * 650 := by norm_num
  have hrbar_hi : (914 / 10 : ℝ) / 8103 * 650 < (7332 / 1000 : ℝ) := by norm_num
  have hxP : (0 : ℝ) < (4938 : ℝ) / 8103 := by norm_num
  have h2_eq : (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have h5_eq : (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have pL2' : (4407 / 10000 : ℝ) < (((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103)) := by
    rw [h2_eq]; exact block_factor_gt (l := 4407 / 10000) 2 (by omega) hxP (by norm_num) (by norm_num)
  have pU2' : (((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103)) < (441 / 1000 : ℝ) := by
    rw [h2_eq]; exact block_factor_lt (u := 441 / 1000) 2 (by omega) hxP (by norm_num) (by norm_num)
  have pL5' : (1638 / 10000 : ℝ) < (((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103)) := by
    rw [h5_eq]; exact block_factor_gt (l := 1638 / 10000) 5 (by omega) hxP (by norm_num) (by norm_num)
  have pU5' : (((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103)) < (1641 / 10000 : ℝ) := by
    rw [h5_eq]; exact block_factor_lt (u := 1641 / 10000) 5 (by omega) hxP (by norm_num) (by norm_num)
  have hpth2_lo : (323 / 100 : ℝ) <
      (((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103)) * ((914 / 10 : ℝ) / 8103 * 650) := by
    have hm1 := mul_lt_mul_of_pos_left hrbar_lo (by norm_num : (0 : ℝ) < 4407 / 10000)
    have hm2 := mul_lt_mul_of_pos_right pL2' (by norm_num : (0 : ℝ) < (914 / 10 : ℝ) / 8103 * 650)
    have hnum : (323 / 100 : ℝ) < (4407 / 10000 : ℝ) * (73315 / 10000 : ℝ) := by norm_num
    linarith only [hnum, hm1, hm2]
  have hpth2_hi :
      (((1 + (4938 : ℝ) / 8103) ^ (1 / 2 : ℝ) - 1) / ((4938 : ℝ) / 8103)) * ((914 / 10 : ℝ) / 8103 * 650) <
        (3235 / 1000 : ℝ) := by
    have hm1 := mul_lt_mul_of_pos_right pU2' (by norm_num : (0 : ℝ) < (914 / 10 : ℝ) / 8103 * 650)
    have hm2 := mul_lt_mul_of_pos_left hrbar_hi (by norm_num : (0 : ℝ) < 441 / 1000)
    have hnum : (441 / 1000 : ℝ) * (7332 / 1000 : ℝ) < (3235 / 1000 : ℝ) := by norm_num
    linarith only [hnum, hm1, hm2]
  have hpth5_lo : (120 / 100 : ℝ) <
      (((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103)) * ((914 / 10 : ℝ) / 8103 * 650) := by
    have hm1 := mul_lt_mul_of_pos_left hrbar_lo (by norm_num : (0 : ℝ) < 1638 / 10000)
    have hm2 := mul_lt_mul_of_pos_right pL5' (by norm_num : (0 : ℝ) < (914 / 10 : ℝ) / 8103 * 650)
    have hnum : (120 / 100 : ℝ) < (1638 / 10000 : ℝ) * (73315 / 10000 : ℝ) := by norm_num
    linarith only [hnum, hm1, hm2]
  have hpth5_hi :
      (((1 + (4938 : ℝ) / 8103) ^ (1 / 5 : ℝ) - 1) / ((4938 : ℝ) / 8103)) * ((914 / 10 : ℝ) / 8103 * 650) <
        (1205 / 1000 : ℝ) := by
    have hm1 := mul_lt_mul_of_pos_right pU5' (by norm_num : (0 : ℝ) < (914 / 10 : ℝ) / 8103 * 650)
    have hm2 := mul_lt_mul_of_pos_left hrbar_hi (by norm_num : (0 : ℝ) < 1641 / 10000)
    have hnum : (1641 / 10000 : ℝ) * (7332 / 1000 : ℝ) < (1205 / 1000 : ℝ) := by norm_num
    linarith only [hnum, hm1, hm2]
  -- Ted Williams +2,000 PA
  have h45 : (1 : ℝ) - (1 / 5 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have hw_5_lo : (160 / 1000 : ℝ) < (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 5 : ℝ)) - 1 := by
    rw [h45]
    have h := lt_rpow_div_nat (a := (1160 / 1000 : ℝ)) (b := 1 + (2000 : ℝ) / 9792)
      4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
    linarith only [h]
  have hw_5_hi : (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 5 : ℝ)) - 1 < (161 / 1000 : ℝ) := by
    rw [h45]
    have h := rpow_div_nat_lt (a := 1 + (2000 : ℝ) / 9792) (b := (1161 / 1000 : ℝ))
      4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
    linarith only [h]
  have hw_2_lo : (97 / 1000 : ℝ) < (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 2 : ℝ)) - 1 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num]
    have h := lt_rpow_div_nat (a := (1097 / 1000 : ℝ)) (b := 1 + (2000 : ℝ) / 9792)
      1 2 (by norm_num) (by norm_num) (by omega) (by norm_num)
    linarith only [h]
  have hw_2_hi : (1 + (2000 : ℝ) / 9792) ^ (1 - (1 / 2 : ℝ)) - 1 < (98 / 1000 : ℝ) := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by norm_num]
    have h := rpow_div_nat_lt (a := 1 + (2000 : ℝ) / 9792) (b := (1098 / 1000 : ℝ))
      1 2 (by norm_num) (by norm_num) (by omega) (by norm_num)
    linarith only [h]
  have hrel2 : (4 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 2 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    norm_num
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨hpth2_lo, hpth2_hi⟩, ⟨hpth5_lo, hpth5_hi⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_fifth_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_fifth_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_fifth_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_fifth_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num⟩, ⟨hw_5_lo, hw_5_hi⟩, ⟨hw_2_lo, hw_2_hi⟩, hrel2⟩

private lemma ruth_pool_bounds :
    ((435 / 10000 : ℝ) < (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) ∧
      (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) < (445 / 10000 : ℝ)) ∧
    (-(695 / 10000 : ℝ) < (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) ∧
      (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) < -(685 / 10000 : ℝ)) := by
  have h2_eq : (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have h5_eq : (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have hrp_5_eq : (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
      Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) =
      (((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10)) /
        ((1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ)) - 1 := by
    unfold Z_pool Z_alpha
    have hrat : ((10628 : ℝ) + 4896) ^ (1 / 5 : ℝ) =
        (10628 : ℝ) ^ (1 / 5 : ℝ) * (1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      congr 1; ring
    rw [hrat]
    have hp1 : (10628 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hp2 : (1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hp1, hp2]
  have hrp_2_eq : (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
      Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) =
      (((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10)) /
        ((1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ)) - 1 := by
    unfold Z_pool Z_alpha
    have hrat : ((10628 : ℝ) + 4896) ^ (1 / 2 : ℝ) =
        (10628 : ℝ) ^ (1 / 2 : ℝ) * (1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      congr 1; ring
    rw [hrat]
    have hp1 : (10628 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hp2 : (1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hp1, hp2]
  have hden5_lo : (10787 / 10000 : ℝ) < (1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) := by
    rw [h5_eq]; exact lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hden5_hi : (1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) < (107875 / 100000 : ℝ) := by
    rw [h5_eq]; exact rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hden2_lo : (12085 / 10000 : ℝ) < (1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) := by
    rw [h2_eq]; exact lt_rpow_div_nat 1 2 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hden2_hi : (1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) < (12087 / 10000 : ℝ) := by
    rw [h2_eq]; exact rpow_div_nat_lt 1 2 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hden5_pos : 0 < (1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hden2_pos : 0 < (1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hrp_5_eq]
    have h1' : (10435 / 10000 : ℝ) < (((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10)) /
        (1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) := by
      rw [lt_div_iff₀ hden5_pos]
      have hm := mul_lt_mul_of_pos_left hden5_hi (by norm_num : (0 : ℝ) < 10435 / 10000)
      linarith only [hm, show (10435 / 10000 : ℝ) * (107875 / 100000) <
        ((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10) by norm_num]
    linarith only [h1']
  · rw [hrp_5_eq]
    have h1' : (((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10)) /
        (1 + (4896 : ℝ) / 10628) ^ (1 / 5 : ℝ) < (10445 / 10000 : ℝ) := by
      rw [div_lt_iff₀ hden5_pos]
      have hm := mul_lt_mul_of_pos_left hden5_lo (by norm_num : (0 : ℝ) < 10445 / 10000)
      linarith only [hm, show ((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10) <
        (10445 / 10000 : ℝ) * (10787 / 10000) by norm_num]
    linarith only [h1']
  · rw [hrp_2_eq]
    have h1' : (9305 / 10000 : ℝ) < (((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10)) /
        (1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) := by
      rw [lt_div_iff₀ hden2_pos]
      have hm := mul_lt_mul_of_pos_left hden2_hi (by norm_num : (0 : ℝ) < 9305 / 10000)
      linarith only [hm, show (9305 / 10000 : ℝ) * (12087 / 10000) <
        ((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10) by norm_num]
    linarith only [h1']
  · rw [hrp_2_eq]
    have h1' : (((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10)) /
        (1 + (4896 : ℝ) / 10628) ^ (1 / 2 : ℝ) < (9315 / 10000 : ℝ) := by
      rw [div_lt_iff₀ hden2_pos]
      have hm := mul_lt_mul_of_pos_left hden2_lo (by norm_num : (0 : ℝ) < 9315 / 10000)
      linarith only [hm, show ((1623 / 10 : ℝ) + 204 / 10) / (1623 / 10) <
        (9315 / 10000 : ℝ) * (12085 / 10000) by norm_num]
    linarith only [h1']

private lemma ruth_twoway_boost_bounds :
    ((715 / 10000 : ℝ) < (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) ∧
      (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) < (725 / 10000 : ℝ)) ∧
    ((165 / 10000 : ℝ) < (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) ∧
      (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) < (175 / 10000 : ℝ)) := by
  have h5_eq : (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have hZ1_5_pos : (0 : ℝ) < Z_alpha (1623 / 10) 10628 (1 / 5) := by unfold Z_alpha; positivity
  have hZ2_5_pos : (0 : ℝ) < Z_alpha (204 / 10) 4896 (1 / 5) := by unfold Z_alpha; positivity
  have hZ2_le_Z1_5 : Z_alpha (204 / 10) 4896 (1 / 5) ≤ Z_alpha (1623 / 10) 10628 (1 / 5) := by
    have h1 : Z_alpha (204 / 10) 4896 (1 / 5) < 5 :=
      z_fifth_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : 5 < Z_alpha (1623 / 10) 10628 (1 / 5) :=
      z_fifth_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [h1, h2]
  have hr2d_5_exact := (twoway_pos_ratio_exact (W₁ := 1623 / 10) (N₁ := 10628)
    (W₂ := 204 / 10) (N₂ := 4896) (α := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    hZ1_5_pos hZ2_5_pos.le hZ2_le_Z1_5).1
  have hg5 : gamma (1 / 5 : ℝ) = 5 / 4 := by unfold gamma; norm_num
  have h1g5 : (1 : ℝ) / gamma (1 / 5 : ℝ) = 4 / 5 := by rw [hg5]; norm_num
  have hρ5_eq : Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5) =
      ((204 / 10 : ℝ) / (1623 / 10)) * ((10628 : ℝ) / 4896) ^ (1 / 5 : ℝ) := by
    unfold Z_alpha
    rw [Real.div_rpow (by norm_num) (by norm_num)]
    have hp1 : (10628 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hp2 : (4896 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hp1, hp2]
  have h10628_lo : (1167 / 1000 : ℝ) < ((10628 : ℝ) / 4896) ^ (1 / 5 : ℝ) := by
    rw [h5_eq]; exact lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h10628_hi : ((10628 : ℝ) / 4896) ^ (1 / 5 : ℝ) < (1168 / 1000 : ℝ) := by
    rw [h5_eq]; exact rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hρ5_lo : (1466 / 10000 : ℝ) < Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5) := by
    rw [hρ5_eq]
    have hm := mul_lt_mul_of_pos_left h10628_lo (by norm_num : (0 : ℝ) < (204 / 10 : ℝ) / (1623 / 10))
    linarith only [hm, show (1466 / 10000 : ℝ) < ((204 / 10 : ℝ) / (1623 / 10)) * (1167 / 1000) by norm_num]
  have hρ5_hi : Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5) < (1469 / 10000 : ℝ) := by
    rw [hρ5_eq]
    have hm := mul_lt_mul_of_pos_left h10628_hi (by norm_num : (0 : ℝ) < (204 / 10 : ℝ) / (1623 / 10))
    linarith only [hm, show ((204 / 10 : ℝ) / (1623 / 10)) * (1168 / 1000) < (1469 / 10000 : ℝ) by norm_num]
  have hρ5_pow_lo : (905 / 10000 : ℝ) <
      (Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5)) ^ gamma (1 / 5) := by
    rw [hg5, show (5 / 4 : ℝ) = ((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num]
    calc (905 / 10000 : ℝ)
        < (1466 / 10000 : ℝ) ^ (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) :=
          lt_rpow_div_nat 5 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
      _ < _ := Real.rpow_lt_rpow (by norm_num) hρ5_lo (by norm_num)
  have hρ5_pow_hi :
      (Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5)) ^ gamma (1 / 5) <
        (912 / 10000 : ℝ) := by
    rw [hg5, show (5 / 4 : ℝ) = ((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num]
    calc (Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5)) ^
          (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))
        < (1469 / 10000 : ℝ) ^ (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow (div_nonneg hZ2_5_pos.le hZ1_5_pos.le) hρ5_hi (by norm_num)
      _ < (912 / 10000 : ℝ) :=
          rpow_div_nat_lt 5 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hfac5_lo : (10715 / 10000 : ℝ) <
      (1 + (Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5)) ^ gamma (1 / 5)) ^
        (1 / gamma (1 / 5)) := by
    rw [h1g5, show (4 / 5 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
    calc (10715 / 10000 : ℝ)
        < (1 + (905 / 10000 : ℝ)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          lt_rpow_div_nat 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
      _ < _ := Real.rpow_lt_rpow (by norm_num) (by linarith only [hρ5_pow_lo]) (by norm_num)
  have hfac5_hi :
      (1 + (Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5)) ^ gamma (1 / 5)) ^
        (1 / gamma (1 / 5)) < (10725 / 10000 : ℝ) := by
    rw [h1g5, show (4 / 5 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
    calc (1 + (Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5)) ^ gamma (1 / 5)) ^
          (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))
        < (1 + (912 / 10000 : ℝ)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow (by positivity) (by linarith only [hρ5_pow_hi]) (by norm_num)
      _ < (10725 / 10000 : ℝ) :=
          rpow_div_nat_lt 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hr2d_5_boost : (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
      Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) =
      (1 + (Z_alpha (204 / 10) 4896 (1 / 5) / Z_alpha (1623 / 10) 10628 (1 / 5)) ^ gamma (1 / 5)) ^
        (1 / gamma (1 / 5)) - 1 := by
    rw [hr2d_5_exact, sub_div, mul_div_cancel_left₀ _ hZ1_5_pos.ne', div_self hZ1_5_pos.ne']
  -- Ruth 2D at α = 1/2
  have hZ1_2_pos : (0 : ℝ) < Z_alpha (1623 / 10) 10628 (1 / 2) := by unfold Z_alpha; positivity
  have hZ2_2_pos : (0 : ℝ) < Z_alpha (204 / 10) 4896 (1 / 2) := by unfold Z_alpha; positivity
  have hZ2_le_Z1_2 : Z_alpha (204 / 10) 4896 (1 / 2) ≤ Z_alpha (1623 / 10) 10628 (1 / 2) := by
    have h1 : Z_alpha (204 / 10) 4896 (1 / 2) < 1 :=
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : 1 < Z_alpha (1623 / 10) 10628 (1 / 2) :=
      z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [h1, h2]
  have hr2d_2_exact := (twoway_pos_ratio_exact (W₁ := 1623 / 10) (N₁ := 10628)
    (W₂ := 204 / 10) (N₂ := 4896) (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    hZ1_2_pos hZ2_2_pos.le hZ2_le_Z1_2).1
  have hg2 : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have h1g2 : (1 : ℝ) / gamma (1 / 2 : ℝ) = 1 / 2 := by rw [hg2]
  have hρ2_pow_eq : (Z_alpha (204 / 10) 4896 (1 / 2) / Z_alpha (1623 / 10) 10628 (1 / 2)) ^ gamma (1 / 2) =
      ((204 / 10 : ℝ) ^ 2 / 4896) / ((1623 / 10 : ℝ) ^ 2 / 10628) := by
    rw [hg2, Real.rpow_two]
    unfold Z_alpha
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [div_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4896), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10628)]
  have hfac2_lo : (10165 / 10000 : ℝ) <
      (1 + (Z_alpha (204 / 10) 4896 (1 / 2) / Z_alpha (1623 / 10) 10628 (1 / 2)) ^ gamma (1 / 2)) ^
        (1 / gamma (1 / 2)) := by
    rw [h1g2, hρ2_pow_eq, ← Real.sqrt_eq_rpow]
    have hlt := Real.sqrt_lt_sqrt (by norm_num)
      (by norm_num : ((10165 / 10000 : ℝ) ^ 2 < 1 + ((204 / 10 : ℝ) ^ 2 / 4896) / ((1623 / 10 : ℝ) ^ 2 / 10628)))
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hfac2_hi :
      (1 + (Z_alpha (204 / 10) 4896 (1 / 2) / Z_alpha (1623 / 10) 10628 (1 / 2)) ^ gamma (1 / 2)) ^
        (1 / gamma (1 / 2)) < (10175 / 10000 : ℝ) := by
    rw [h1g2, hρ2_pow_eq, ← Real.sqrt_eq_rpow]
    have hlt := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : (1 + ((204 / 10 : ℝ) ^ 2 / 4896) / ((1623 / 10 : ℝ) ^ 2 / 10628) < (10175 / 10000 : ℝ) ^ 2))
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hr2d_2_boost : (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
      Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) =
      (1 + (Z_alpha (204 / 10) 4896 (1 / 2) / Z_alpha (1623 / 10) 10628 (1 / 2)) ^ gamma (1 / 2)) ^
        (1 / gamma (1 / 2)) - 1 := by
    rw [hr2d_2_exact, sub_div, mul_div_cancel_left₀ _ hZ1_2_pos.ne', div_self hZ1_2_pos.ne']
  exact ⟨⟨by rw [hr2d_5_boost]; linarith only [hfac5_lo],
      by rw [hr2d_5_boost]; linarith only [hfac5_hi]⟩,
    ⟨by rw [hr2d_2_boost]; linarith only [hfac2_lo],
      by rw [hr2d_2_boost]; linarith only [hfac2_hi]⟩⟩

/-- Worked two-coordinate and partition-dependence examples in `zwar_paper.tex`:
* Section 6.4 (`sec:twoway_empirical`): Ruth pooling (`+4.4%` at `1/5`, `-6.9%` at `1/2`) and
  two-coordinate boost (`+7.2%` at `1/5`, `+1.7%` at `1/2`);
* Remark 5 (`rem:partition`): hypothetical split of Ruth's batting record (`1.574 → 1.585`);
* Appendix B (`app:twoway`): Cy Young `Z_{1/2}` (`0.965`), pooled (`0.906`), and two-way (`0.964`). -/
theorem paper_ruth_cy_young_worked_examples :
    -- Ruth pooling and two-way percentages (Sec. 6.4)
    ((435 / 10000 : ℝ) < (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) ∧
      (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) < (445 / 10000 : ℝ)) ∧
    (-(695 / 10000 : ℝ) < (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) ∧
      (Z_pool (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) < -(685 / 10000 : ℝ)) ∧
    ((715 / 10000 : ℝ) < (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) ∧
      (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 5) -
        Z_alpha (1623 / 10) 10628 (1 / 5)) / Z_alpha (1623 / 10) 10628 (1 / 5) < (725 / 10000 : ℝ)) ∧
    ((165 / 10000 : ℝ) < (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) ∧
      (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) -
        Z_alpha (1623 / 10) 10628 (1 / 2)) / Z_alpha (1623 / 10) 10628 (1 / 2) < (175 / 10000 : ℝ)) ∧
    -- Ruth hypothetical batting split (Remark 5)
    ((15735 / 10000 : ℝ) < Z_alpha (1623 / 10) 10628 (1 / 2) ∧
      Z_alpha (1623 / 10) 10628 (1 / 2) < (15745 / 10000 : ℝ)) ∧
    ((15845 / 10000 : ℝ) < Z_twoway 30 2500 (1323 / 10) 8128 (1 / 2) ∧
      Z_twoway 30 2500 (1323 / 10) 8128 (1 / 2) < (15855 / 10000 : ℝ)) ∧
    Z_alpha (1623 / 10) 10628 (1 / 2) < Z_twoway 30 2500 (1323 / 10) 8128 (1 / 2) ∧
    -- Cy Young Z_{1/2} (Appendix B)
    ((9645 / 10000 : ℝ) < Z_alpha (1659 / 10) 29565 (1 / 2) ∧
      Z_alpha (1659 / 10) 29565 (1 / 2) < (9655 / 10000 : ℝ)) ∧
    ((9055 / 10000 : ℝ) < Z_pool (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) ∧
      Z_pool (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) < (9065 / 10000 : ℝ)) ∧
    ((9635 / 10000 : ℝ) < Z_twoway (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) ∧
      Z_twoway (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) < (9645 / 10000 : ℝ)) := by
  have hrs_1_lo := z_half_gt (W := 1623 / 10) (N := 10628) (l := 15735 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrs_1_hi := z_half_lt (W := 1623 / 10) (N := 10628) (u := 15745 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrs_2_eq : Z_twoway 30 2500 (1323 / 10) 8128 (1 / 2) =
      Real.sqrt ((30 : ℝ) ^ 2 / 2500 + (1323 / 10 : ℝ) ^ 2 / 8128) := by
    rw [Z_twoway_half_both_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    unfold Z_alpha
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_pow, div_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  have hrs_2_lo : (15845 / 10000 : ℝ) < Z_twoway 30 2500 (1323 / 10) 8128 (1 / 2) := by
    rw [hrs_2_eq]
    have hlt := Real.sqrt_lt_sqrt (by norm_num)
      (by norm_num : ((15845 / 10000 : ℝ) ^ 2 < (30 : ℝ) ^ 2 / 2500 + (1323 / 10 : ℝ) ^ 2 / 8128))
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hrs_2_hi : Z_twoway 30 2500 (1323 / 10) 8128 (1 / 2) < (15855 / 10000 : ℝ) := by
    rw [hrs_2_eq]
    have hlt := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : ((30 : ℝ) ^ 2 / 2500 + (1323 / 10 : ℝ) ^ 2 / 8128 < (15855 / 10000 : ℝ) ^ 2))
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hcy_p_lo : (9055 / 10000 : ℝ) < Z_pool (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) := by
    change (9055 / 10000 : ℝ) < Z_alpha (-(22 / 10) + 1659 / 10) (3107 + 29565) (1 / 2)
    exact z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcy_p_hi : Z_pool (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) < (9065 / 10000 : ℝ) := by
    change Z_alpha (-(22 / 10) + 1659 / 10) (3107 + 29565) (1 / 2) < (9065 / 10000 : ℝ)
    exact z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcy_2_eq : Z_twoway (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) =
      Real.sqrt ((1659 / 10 : ℝ) ^ 2 / 29565 - (22 / 10 : ℝ) ^ 2 / 3107) := by
    rw [Z_twoway_half_opposite_sign_symm (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    unfold Z_alpha
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [div_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29565), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3107)]
    have hpos : (0 : ℝ) < 1659 ^ 2 / 10 ^ 2 / 29565 - (-(22 / 10 : ℝ)) ^ 2 / 3107 := by norm_num
    rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]
    ring_nf
  have hcy_2_lo : (9635 / 10000 : ℝ) < Z_twoway (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) := by
    rw [hcy_2_eq]
    have hlt := Real.sqrt_lt_sqrt (by norm_num)
      (by norm_num : ((9635 / 10000 : ℝ) ^ 2 < (1659 / 10 : ℝ) ^ 2 / 29565 - (22 / 10 : ℝ) ^ 2 / 3107))
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  have hcy_2_hi : Z_twoway (-(22 / 10)) 3107 (1659 / 10) 29565 (1 / 2) < (9645 / 10000 : ℝ) := by
    rw [hcy_2_eq]
    have hlt := Real.sqrt_lt_sqrt (by positivity)
      (by norm_num : ((1659 / 10 : ℝ) ^ 2 / 29565 - (22 / 10 : ℝ) ^ 2 / 3107 < (9645 / 10000 : ℝ) ^ 2))
    rwa [Real.sqrt_sq (by norm_num)] at hlt
  exact ⟨ruth_pool_bounds.1, ruth_pool_bounds.2,
    ruth_twoway_boost_bounds.1, ruth_twoway_boost_bounds.2,
    ⟨hrs_1_lo, hrs_1_hi⟩, ⟨hrs_2_lo, hrs_2_hi⟩, by linarith only [hrs_1_hi, hrs_2_lo],
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨hcy_p_lo, hcy_p_hi⟩, ⟨hcy_2_lo, hcy_2_hi⟩⟩

/-! ### 15.17 Worked Examples: Ruth–Bonds Crossover, Negative Secondary Penalties, Rounding Shifts, and Checkpoints -/

/-- Section 6.1 (`sec:hitters`): Babe Ruth (`162.3 WAR` in `10,628 PA`) beats Barry Bonds
(`162.8 WAR` in `12,606 PA`) in `Z_α` iff `α > α_cross`, with `0.017 < α_cross < 0.02`.
In particular, Bonds leads at `α = 0`, while Ruth leads at `α = 1/5` and `α = 1/2`. -/
theorem paper_ruth_bonds_crossover :
    let α_cross := Real.log ((1628 / 10 : ℝ) / (1623 / 10)) / Real.log ((12606 : ℝ) / 10628)
    (∀ α : ℝ, Z_alpha (1623 / 10) 10628 α > Z_alpha (1628 / 10) 12606 α ↔ α > α_cross) ∧
    ((17 / 1000 : ℝ) < α_cross ∧ α_cross < (2 / 100 : ℝ)) ∧
    Z_alpha (1623 / 10) 10628 0 < Z_alpha (1628 / 10) 12606 0 ∧
    Z_alpha (1623 / 10) 10628 (1 / 5) > Z_alpha (1628 / 10) 12606 (1 / 5) ∧
    Z_alpha (1623 / 10) 10628 (1 / 2) > Z_alpha (1628 / 10) 12606 (1 / 2) := by
  intro α_cross
  have hiff : ∀ α : ℝ,
      Z_alpha (1623 / 10) 10628 α > Z_alpha (1628 / 10) 12606 α ↔ α > α_cross :=
    fun α => z_alpha_crossover_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlogN : 0 < Real.log ((12606 : ℝ) / 10628) := Real.log_pos (by norm_num)
  have hW_pos : (0 : ℝ) < (1628 / 10 : ℝ) / (1623 / 10) := by norm_num
  have hpow_hi : ((12606 : ℝ) / 10628) < ((1628 / 10 : ℝ) / (1623 / 10)) ^ (56 : ℕ) := by
    norm_num
  have hpow_lo : ((1628 / 10 : ℝ) / (1623 / 10)) ^ (50 : ℕ) < (12606 : ℝ) / 10628 := by
    norm_num
  have hlog_hi : Real.log ((12606 : ℝ) / 10628) <
      (56 : ℝ) * Real.log ((1628 / 10 : ℝ) / (1623 / 10)) := by
    have h1 := (Real.log_lt_log_iff (by norm_num) (pow_pos hW_pos 56)).mpr hpow_hi
    rwa [← Real.rpow_natCast ((1628 / 10 : ℝ) / (1623 / 10)) 56, Real.log_rpow hW_pos] at h1
  have hlog_lo : (50 : ℝ) * Real.log ((1628 / 10 : ℝ) / (1623 / 10)) <
      Real.log ((12606 : ℝ) / 10628) := by
    have h1 := (Real.log_lt_log_iff (pow_pos hW_pos 50) (by norm_num)).mpr hpow_lo
    rwa [← Real.rpow_natCast ((1628 / 10 : ℝ) / (1623 / 10)) 50, Real.log_rpow hW_pos] at h1
  have hα_gt : (17 / 1000 : ℝ) < α_cross := by
    have h156 : (1 / 56 : ℝ) < α_cross := by
      dsimp [α_cross]
      rw [div_lt_div_iff₀ (by norm_num) hlogN]
      linarith only [hlog_hi]
    linarith only [h156]
  have hα_lt : α_cross < (2 / 100 : ℝ) := by
    dsimp [α_cross]
    rw [div_lt_iff₀ hlogN]
    linarith only [hlog_lo]
  refine ⟨hiff, ⟨hα_gt, hα_lt⟩, ?_, (hiff _).mpr (by linarith only [hα_lt]),
    (hiff _).mpr (by linarith only [hα_lt])⟩
  simp [Z_alpha]
  norm_num

private lemma Z_twoway_swap (W_pos PA W_pitch BF α : ℝ) :
    Z_twoway W_pos PA W_pitch BF α = Z_twoway W_pitch BF W_pos PA α := by
  unfold Z_twoway I_twoway
  rw [add_comm]

private lemma neg_secondary_drop_half_bounds {W_pos PA W_pitch BF l u : ℝ}
    (hW_pos : W_pos < 0) (hW_pitch : 0 < W_pitch) (hPA : 0 < PA) (hBF : 0 < BF)
    (hl : -1 < l) (hu : -1 < u)
    (hlo : (1 + l) ^ 2 < 1 - (W_pos ^ 2 / PA) / (W_pitch ^ 2 / BF))
    (hhi : 1 - (W_pos ^ 2 / PA) / (W_pitch ^ 2 / BF) < (1 + u) ^ 2) :
    l < (Z_twoway W_pos PA W_pitch BF (1 / 2) - Z_alpha W_pitch BF (1 / 2)) /
        Z_alpha W_pitch BF (1 / 2) ∧
      (Z_twoway W_pos PA W_pitch BF (1 / 2) - Z_alpha W_pitch BF (1 / 2)) /
        Z_alpha W_pitch BF (1 / 2) < u := by
  have hZ1_pos : 0 < Z_alpha W_pitch BF (1 / 2) := by unfold Z_alpha; positivity
  have hZ2_neg : Z_alpha W_pos PA (1 / 2) < 0 := by
    unfold Z_alpha
    exact div_neg_of_neg_of_pos hW_pos (Real.rpow_pos_of_pos hPA _)
  have hρ_sq : (-Z_alpha W_pos PA (1 / 2) / Z_alpha W_pitch BF (1 / 2)) ^ 2 =
      (W_pos ^ 2 / PA) / (W_pitch ^ 2 / BF) := by
    unfold Z_alpha
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [div_pow, neg_pow_two]
    rw [Real.sq_sqrt hPA.le, Real.sq_sqrt hBF.le]
  have hρ_sq_lt : (-Z_alpha W_pos PA (1 / 2) / Z_alpha W_pitch BF (1 / 2)) ^ 2 < 1 := by
    have h0 : 0 < (1 + l) ^ 2 := sq_pos_of_pos (by linarith only [hl])
    rw [hρ_sq]
    linarith only [h0, hlo]
  have hρ_lt1 : -Z_alpha W_pos PA (1 / 2) / Z_alpha W_pitch BF (1 / 2) < 1 := by
    by_contra hge
    have hsq : 1 ≤ (-Z_alpha W_pos PA (1 / 2) / Z_alpha W_pitch BF (1 / 2)) ^ 2 := by
      nlinarith only [not_lt.mp hge]
    linarith only [hρ_sq_lt, hsq]
  have hle : -Z_alpha W_pos PA (1 / 2) ≤ Z_alpha W_pitch BF (1 / 2) :=
    (div_lt_one hZ1_pos).mp hρ_lt1 |>.le
  have hexact := twoway_opp_sign_ratio_exact hBF hPA (by norm_num) hW_pitch hW_pos.le hle
  rw [← Z_twoway_swap] at hexact
  have hg2 : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hratio_eq :
      (Z_twoway W_pos PA W_pitch BF (1 / 2) - Z_alpha W_pitch BF (1 / 2)) /
          Z_alpha W_pitch BF (1 / 2) =
        Real.sqrt (1 - (W_pos ^ 2 / PA) / (W_pitch ^ 2 / BF)) - 1 := by
    rw [hexact, sub_div, mul_div_cancel_left₀ _ hZ1_pos.ne', div_self hZ1_pos.ne',
      hg2, show (1 : ℝ) / 2 = 1 / 2 by norm_num, Real.rpow_two, hρ_sq, ← Real.sqrt_eq_rpow]
  have hsqrt_lo : 1 + l < Real.sqrt (1 - (W_pos ^ 2 / PA) / (W_pitch ^ 2 / BF)) := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hlo
    rwa [Real.sqrt_sq (by linarith only [hl])] at hlt
  have hsqrt_hi : Real.sqrt (1 - (W_pos ^ 2 / PA) / (W_pitch ^ 2 / BF)) < 1 + u := by
    have hrad_nn : 0 ≤ 1 - (W_pos ^ 2 / PA) / (W_pitch ^ 2 / BF) := by
      have : 0 ≤ (1 + l) ^ 2 := sq_nonneg _
      linarith only [this, hlo]
    have hlt := Real.sqrt_lt_sqrt hrad_nn hhi
    rwa [Real.sqrt_sq (by linarith only [hu])] at hlt
  rw [hratio_eq]
  exact ⟨by linarith only [hsqrt_lo], by linarith only [hsqrt_hi]⟩

private lemma neg_secondary_drop_fifth_bounds {W_pos PA W_pitch BF l u g_lo g_hi : ℝ}
    (hW_pos : W_pos < 0) (hW_pitch : 0 < W_pitch) (hPA : 0 < PA) (hBF : 0 < BF)
    (hl : -1 < l) (hu : -1 < u) (hg_lo : 0 ≤ g_lo) (hg_hi_pos : 0 < g_hi) (hg_hi : g_hi < 1)
    (hC_lo : g_lo ^ 4 < ((-W_pos) / W_pitch) ^ 5 * (BF / PA))
    (hC_hi : ((-W_pos) / W_pitch) ^ 5 * (BF / PA) < g_hi ^ 4)
    (hlo : (1 + l) ^ 5 < (1 - g_hi) ^ 4)
    (hhi : (1 - g_lo) ^ 4 < (1 + u) ^ 5) :
    l < (Z_twoway W_pos PA W_pitch BF (1 / 5) - Z_alpha W_pitch BF (1 / 5)) /
        Z_alpha W_pitch BF (1 / 5) ∧
      (Z_twoway W_pos PA W_pitch BF (1 / 5) - Z_alpha W_pitch BF (1 / 5)) /
        Z_alpha W_pitch BF (1 / 5) < u := by
  let Z₁ := Z_alpha W_pitch BF (1 / 5)
  let Z₂ := Z_alpha W_pos PA (1 / 5)
  let ρ := (-Z₂) / Z₁
  let C := ((-W_pos) / W_pitch) ^ 5 * (BF / PA)
  have hZ1_pos : 0 < Z₁ := by dsimp [Z₁, Z_alpha]; positivity
  have hZ2_neg : Z₂ < 0 := by
    dsimp [Z₂, Z_alpha]
    exact div_neg_of_neg_of_pos hW_pos (Real.rpow_pos_of_pos hPA _)
  have hρ_pos : 0 < ρ := div_pos (neg_pos.mpr hZ2_neg) hZ1_pos
  have hW_neg : 0 < -W_pos := neg_pos.mpr hW_pos
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hρ_eq : ρ = ((-W_pos) / W_pitch) * (BF / PA) ^ (1 / 5 : ℝ) := by
    dsimp [ρ, Z₁, Z₂, Z_alpha]
    rw [Real.div_rpow hBF.le hPA.le]
    have hp1 : BF ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hBF _).ne'
    have hp2 : PA ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hPA _).ne'
    field_simp [hp1, hp2, hW_pitch.ne']
  have hρ_pow5 : ρ ^ (5 : ℕ) = C := by
    rw [hρ_eq, mul_pow]
    have h5 : ((BF / PA) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = BF / PA := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hBF hPA).le]
      norm_num
    rw [h5]
  have hg_hi4_lt1 : g_hi ^ 4 < 1 := pow_lt_one₀ hg_hi_pos.le hg_hi (by omega)
  have hρ_lt1 : ρ < 1 := by
    by_contra hge
    have h5 : (1 : ℝ) ≤ ρ ^ (5 : ℕ) := one_le_pow₀ (not_lt.mp hge)
    linarith only [hρ_pow5, hC_hi, hg_hi4_lt1, h5]
  have hle : -Z₂ ≤ Z₁ := ((div_lt_one hZ1_pos).mp hρ_lt1).le
  have hexact := twoway_opp_sign_ratio_exact hBF hPA (by norm_num) hW_pitch hW_pos.le hle
  rw [← Z_twoway_swap] at hexact
  have hg5 : gamma (1 / 5 : ℝ) = 5 / 4 := by unfold gamma; norm_num
  have h1g5 : (1 : ℝ) / gamma (1 / 5 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by
    rw [hg5]; norm_num
  have hρ_pow_eq : ρ ^ gamma (1 / 5) = C ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) := by
    rw [hg5, show (5 / 4 : ℝ) = ((5 : ℕ) : ℝ) * (1 / 4 : ℝ) by norm_num,
      Real.rpow_mul hρ_pos.le, Real.rpow_natCast, hρ_pow5]
    norm_num
  have hC_lo' : g_lo < C ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) :=
    lt_rpow_div_nat 1 4 hg_lo hC_pos.le (by omega) (by simpa using hC_lo)
  have hC_hi' : C ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) < g_hi :=
    rpow_div_nat_lt 1 4 hC_pos.le hg_hi_pos.le (by omega) (by simpa using hC_hi)
  have hbase_lo : 1 - g_hi < 1 - ρ ^ gamma (1 / 5) := by rw [hρ_pow_eq]; linarith only [hC_hi']
  have hbase_hi : 1 - ρ ^ gamma (1 / 5) < 1 - g_lo := by rw [hρ_pow_eq]; linarith only [hC_lo']
  have h45_pos : (0 : ℝ) < ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have hfac_lo : 1 + l < (1 - ρ ^ gamma (1 / 5)) ^ (1 / gamma (1 / 5)) := by
    rw [h1g5]
    have h1 := lt_rpow_div_nat (a := 1 + l) (b := 1 - g_hi) 4 5 (by linarith only [hl])
      (by linarith only [hg_hi]) (by omega) hlo
    have h2 := Real.rpow_lt_rpow (by linarith only [hg_hi]) hbase_lo h45_pos
    exact h1.trans h2
  have hfac_hi : (1 - ρ ^ gamma (1 / 5)) ^ (1 / gamma (1 / 5)) < 1 + u := by
    rw [h1g5]
    have hnn : 0 ≤ 1 - ρ ^ gamma (1 / 5) := by linarith only [hg_hi, hbase_lo]
    have h1 := Real.rpow_lt_rpow hnn hbase_hi h45_pos
    have h2 := rpow_div_nat_lt (a := 1 - g_lo) (b := 1 + u) 4 5
      (by linarith only [hg_lo, hg_hi, hbase_lo, hbase_hi])
      (by linarith only [hu]) (by omega) hhi
    exact h1.trans h2
  have hratio_eq :
      (Z_twoway W_pos PA W_pitch BF (1 / 5) - Z₁) / Z₁ =
        (1 - ρ ^ gamma (1 / 5)) ^ (1 / gamma (1 / 5)) - 1 := by
    rw [hexact, sub_div, mul_div_cancel_left₀ _ hZ1_pos.ne', div_self hZ1_pos.ne']
  rw [hratio_eq]
  exact ⟨by linarith only [hfac_lo], by linarith only [hfac_hi]⟩

/-- Section 6.4 (`sec:twoway_empirical`): negative-secondary percentage drops at `α = 1/5` and
`α = 1/2` (within `±0.05%` brackets matching `01_verify_arithmetic.py:231-237`), and strictly larger
fractional penalties at `α = 1/5` than under quadrature at `α = 1/2`:
* Lefty Grove (`-6.5` in `1,580 PA`, `113.2` in `16,622 BF`): `-4.1%` vs. `-1.7%`;
* Randy Johnson (`-2.5` in `691 PA`, `103.5` in `17,067 BF`): `-1.7%` vs. `-0.7%`;
* Pedro Martínez (`-2.2` in `518 PA`, `86.1` in `11,394 BF`): `-1.8%` vs. `-0.7%`. -/
theorem paper_neg_secondary_worked_examples :
    -- Lefty Grove: -4.1% (α = 1/5) and -1.7% (α = 1/2)
    (-(415 / 10000 : ℝ) < (Z_twoway (-(65 / 10)) 1580 (1132 / 10) 16622 (1 / 5) -
        Z_alpha (1132 / 10) 16622 (1 / 5)) / Z_alpha (1132 / 10) 16622 (1 / 5) ∧
      (Z_twoway (-(65 / 10)) 1580 (1132 / 10) 16622 (1 / 5) -
        Z_alpha (1132 / 10) 16622 (1 / 5)) / Z_alpha (1132 / 10) 16622 (1 / 5) < -(405 / 10000 : ℝ)) ∧
    (-(175 / 10000 : ℝ) < (Z_twoway (-(65 / 10)) 1580 (1132 / 10) 16622 (1 / 2) -
        Z_alpha (1132 / 10) 16622 (1 / 2)) / Z_alpha (1132 / 10) 16622 (1 / 2) ∧
      (Z_twoway (-(65 / 10)) 1580 (1132 / 10) 16622 (1 / 2) -
        Z_alpha (1132 / 10) 16622 (1 / 2)) / Z_alpha (1132 / 10) 16622 (1 / 2) < -(165 / 10000 : ℝ)) ∧
    (Z_twoway (-(65 / 10)) 1580 (1132 / 10) 16622 (1 / 5) -
        Z_alpha (1132 / 10) 16622 (1 / 5)) / Z_alpha (1132 / 10) 16622 (1 / 5) <
      (Z_twoway (-(65 / 10)) 1580 (1132 / 10) 16622 (1 / 2) -
        Z_alpha (1132 / 10) 16622 (1 / 2)) / Z_alpha (1132 / 10) 16622 (1 / 2) ∧
    -- Randy Johnson: -1.7% (α = 1/5) and -0.7% (α = 1/2)
    (-(175 / 10000 : ℝ) < (Z_twoway (-(25 / 10)) 691 (1035 / 10) 17067 (1 / 5) -
        Z_alpha (1035 / 10) 17067 (1 / 5)) / Z_alpha (1035 / 10) 17067 (1 / 5) ∧
      (Z_twoway (-(25 / 10)) 691 (1035 / 10) 17067 (1 / 5) -
        Z_alpha (1035 / 10) 17067 (1 / 5)) / Z_alpha (1035 / 10) 17067 (1 / 5) < -(165 / 10000 : ℝ)) ∧
    (-(75 / 10000 : ℝ) < (Z_twoway (-(25 / 10)) 691 (1035 / 10) 17067 (1 / 2) -
        Z_alpha (1035 / 10) 17067 (1 / 2)) / Z_alpha (1035 / 10) 17067 (1 / 2) ∧
      (Z_twoway (-(25 / 10)) 691 (1035 / 10) 17067 (1 / 2) -
        Z_alpha (1035 / 10) 17067 (1 / 2)) / Z_alpha (1035 / 10) 17067 (1 / 2) < -(65 / 10000 : ℝ)) ∧
    (Z_twoway (-(25 / 10)) 691 (1035 / 10) 17067 (1 / 5) -
        Z_alpha (1035 / 10) 17067 (1 / 5)) / Z_alpha (1035 / 10) 17067 (1 / 5) <
      (Z_twoway (-(25 / 10)) 691 (1035 / 10) 17067 (1 / 2) -
        Z_alpha (1035 / 10) 17067 (1 / 2)) / Z_alpha (1035 / 10) 17067 (1 / 2) ∧
    -- Pedro Martínez: -1.8% (α = 1/5) and -0.7% (α = 1/2)
    (-(185 / 10000 : ℝ) < (Z_twoway (-(22 / 10)) 518 (861 / 10) 11394 (1 / 5) -
        Z_alpha (861 / 10) 11394 (1 / 5)) / Z_alpha (861 / 10) 11394 (1 / 5) ∧
      (Z_twoway (-(22 / 10)) 518 (861 / 10) 11394 (1 / 5) -
        Z_alpha (861 / 10) 11394 (1 / 5)) / Z_alpha (861 / 10) 11394 (1 / 5) < -(175 / 10000 : ℝ)) ∧
    (-(75 / 10000 : ℝ) < (Z_twoway (-(22 / 10)) 518 (861 / 10) 11394 (1 / 2) -
        Z_alpha (861 / 10) 11394 (1 / 2)) / Z_alpha (861 / 10) 11394 (1 / 2) ∧
      (Z_twoway (-(22 / 10)) 518 (861 / 10) 11394 (1 / 2) -
        Z_alpha (861 / 10) 11394 (1 / 2)) / Z_alpha (861 / 10) 11394 (1 / 2) < -(65 / 10000 : ℝ)) ∧
    (Z_twoway (-(22 / 10)) 518 (861 / 10) 11394 (1 / 5) -
        Z_alpha (861 / 10) 11394 (1 / 5)) / Z_alpha (861 / 10) 11394 (1 / 5) <
      (Z_twoway (-(22 / 10)) 518 (861 / 10) 11394 (1 / 2) -
        Z_alpha (861 / 10) 11394 (1 / 2)) / Z_alpha (861 / 10) 11394 (1 / 2) := by
  have hg5 := neg_secondary_drop_fifth_bounds
    (W_pos := -(65 / 10)) (PA := 1580) (W_pitch := 1132 / 10) (BF := 16622)
    (l := -(415 / 10000)) (u := -(405 / 10000)) (g_lo := 253 / 5000) (g_hi := 507 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg2 := neg_secondary_drop_half_bounds
    (W_pos := -(65 / 10)) (PA := 1580) (W_pitch := 1132 / 10) (BF := 16622)
    (l := -(175 / 10000)) (u := -(165 / 10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrj5 := neg_secondary_drop_fifth_bounds
    (W_pos := -(25 / 10)) (PA := 691) (W_pitch := 1035 / 10) (BF := 17067)
    (l := -(175 / 10000)) (u := -(165 / 10000)) (g_lo := 53 / 2500) (g_hi := 213 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrj2 := neg_secondary_drop_half_bounds
    (W_pos := -(25 / 10)) (PA := 691) (W_pitch := 1035 / 10) (BF := 17067)
    (l := -(75 / 10000)) (u := -(65 / 10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp5 := neg_secondary_drop_fifth_bounds
    (W_pos := -(22 / 10)) (PA := 518) (W_pitch := 861 / 10) (BF := 11394)
    (l := -(185 / 10000)) (u := -(175 / 10000)) (g_lo := 221 / 10000) (g_hi := 111 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp2 := neg_secondary_drop_half_bounds
    (W_pos := -(22 / 10)) (PA := 518) (W_pitch := 861 / 10) (BF := 11394)
    (l := -(75 / 10000)) (u := -(65 / 10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hg5, hg2, by linarith only [hg5.2, hg2.1],
    hrj5, hrj2, by linarith only [hrj5.2, hrj2.1],
    hp5, hp2, by linarith only [hp5.2, hp2.1]⟩

private lemma half_rounding_shift_bracket {N l u : ℝ}
    (hN : 0 < N) (hl : 0 < l) (hu : 0 < u)
    (hlo : l ^ 2 * N < (5 / 100 : ℝ) ^ 2)
    (hhi : (5 / 100 : ℝ) ^ 2 < u ^ 2 * N) :
    l < (5 / 100 : ℝ) / Real.sqrt N ∧ (5 / 100 : ℝ) / Real.sqrt N < u ∧
      ∀ W : ℝ, |Z_alpha (W + 5 / 100) N (1 / 2) - Z_alpha W N (1 / 2)| =
        (5 / 100 : ℝ) / Real.sqrt N := by
  have hz_eq : Z_alpha (5 / 100 : ℝ) N (1 / 2) = (5 / 100 : ℝ) / Real.sqrt N := by
    unfold Z_alpha
    rw [Real.sqrt_eq_rpow]
  have hgt : l < (5 / 100 : ℝ) / Real.sqrt N := by
    rw [← hz_eq]
    exact z_half_gt (by norm_num) hN hl hlo
  have hlt : (5 / 100 : ℝ) / Real.sqrt N < u := by
    rw [← hz_eq]
    exact z_half_lt (by norm_num) hN hu hhi
  refine ⟨hgt, hlt, fun W => ?_⟩
  have hsh := (app_h_rounding_shift (W := W) (ΔW := 5 / 100) (N := N) (α := 1 / 2) hN).2
  rwa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 100), ← Real.sqrt_eq_rpow] at hsh

/-- Appendices F and H (`app:units`, `app:uncert`):
* App. H (`L1148`): individual `Z_{1/2}` rounding shifts `0.05 / √N` bracketed to `0.0007` (Rivera,
  `5,103 BF`), `0.0005` (Kershaw, `11,279 BF`), `0.0004` (Randy Johnson, `17,067 BF`), and `0.0003`
  (Maddux, `20,421 BF`), matching `|Z_{1/2}(W + 0.05, N) - Z_{1/2}(W, N)|` via `app_h_rounding_shift`.
* App. F (`L1122`): zero-exposure floor `Z_alpha_floored` gives `-1/2` for Herb Washington (`W = -0.5, N = 0`)
  and `3/10` for a hypothetical `0-PA` player (`W = 0.3, N = 0`).
* App. F (`L1129`): Dwight Gooden's `1986–1998` block (`30.6 WAR` in `8,762 BF`) strictly exceeds the
  Proposition 1 finite-block threshold (`≈ 2.23 / 820 BF`) over his `1984–1985` baseline (`17.7 WAR`
  in `1,944 BF`), raising his `Z_{1/2}` from `≈ 0.401` to `≈ 0.467`. -/
theorem paper_rounding_and_checkpoint_examples :
    -- App. H: individual ±0.05 WAR rounding shifts at α = 1/2
    ((65 / 100000 : ℝ) < (5 / 100 : ℝ) / Real.sqrt 5103 ∧
      (5 / 100 : ℝ) / Real.sqrt 5103 < (75 / 100000 : ℝ) ∧
      ∀ W : ℝ, |Z_alpha (W + 5 / 100) 5103 (1 / 2) - Z_alpha W 5103 (1 / 2)| =
        (5 / 100 : ℝ) / Real.sqrt 5103) ∧
    ((45 / 100000 : ℝ) < (5 / 100 : ℝ) / Real.sqrt 11279 ∧
      (5 / 100 : ℝ) / Real.sqrt 11279 < (55 / 100000 : ℝ) ∧
      ∀ W : ℝ, |Z_alpha (W + 5 / 100) 11279 (1 / 2) - Z_alpha W 11279 (1 / 2)| =
        (5 / 100 : ℝ) / Real.sqrt 11279) ∧
    ((35 / 100000 : ℝ) < (5 / 100 : ℝ) / Real.sqrt 17067 ∧
      (5 / 100 : ℝ) / Real.sqrt 17067 < (45 / 100000 : ℝ) ∧
      ∀ W : ℝ, |Z_alpha (W + 5 / 100) 17067 (1 / 2) - Z_alpha W 17067 (1 / 2)| =
        (5 / 100 : ℝ) / Real.sqrt 17067) ∧
    ((25 / 100000 : ℝ) < (5 / 100 : ℝ) / Real.sqrt 20421 ∧
      (5 / 100 : ℝ) / Real.sqrt 20421 < (35 / 100000 : ℝ) ∧
      ∀ W : ℝ, |Z_alpha (W + 5 / 100) 20421 (1 / 2) - Z_alpha W 20421 (1 / 2)| =
        (5 / 100 : ℝ) / Real.sqrt 20421) ∧
    -- App. F: Herb Washington and hypothetical 0-PA zero-exposure floor
    (∀ α : ℝ, Z_alpha_floored (-(1 / 2) : ℝ) 0 α = -(1 / 2) ∧
      Z_alpha_floored (3 / 10 : ℝ) 0 α = 3 / 10) ∧
    -- App. F: Gooden 1986–1998 block vs. 1984–1985 baseline
    ((4005 / 10000 : ℝ) < Z_alpha (177 / 10) 1944 (1 / 2) ∧
      Z_alpha (177 / 10) 1944 (1 / 2) < (4015 / 10000 : ℝ)) ∧
    ((4665 / 10000 : ℝ) < Z_alpha ((177 / 10) + 306 / 10) (1944 + 8762) (1 / 2) ∧
      Z_alpha ((177 / 10) + 306 / 10) (1944 + 8762) (1 / 2) < (4675 / 10000 : ℝ)) ∧
    ((2225 / 1000 : ℝ) < (((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944)) *
        ((177 / 10 : ℝ) / 1944 * 820) ∧
      (((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944)) *
        ((177 / 10 : ℝ) / 1944 * 820) < (2235 / 1000 : ℝ)) ∧
    (((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944)) *
        ((177 / 10 : ℝ) / 1944) < (306 / 10 : ℝ) / 8762 ∧
    Z_alpha (177 / 10) 1944 (1 / 2) <
      Z_alpha ((177 / 10) + 306 / 10) (1944 + 8762) (1 / 2) := by
  have hriv := half_rounding_shift_bracket (N := 5103) (l := 65 / 100000) (u := 75 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hker := half_rounding_shift_bracket (N := 11279) (l := 45 / 100000) (u := 55 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrj := half_rounding_shift_bracket (N := 17067) (l := 35 / 100000) (u := 45 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmad := half_rounding_shift_bracket (N := 20421) (l := 25 / 100000) (u := 35 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzero : ∀ α : ℝ, Z_alpha_floored (-(1 / 2) : ℝ) 0 α = -(1 / 2) ∧
      Z_alpha_floored (3 / 10 : ℝ) 0 α = 3 / 10 := fun _ =>
    ⟨z_alpha_floored_of_le_one (by norm_num), z_alpha_floored_of_le_one (by norm_num)⟩
  have h2_eq : (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  have hxg : (0 : ℝ) < (8762 : ℝ) / 1944 := by norm_num
  have hgL : (2985 / 10000 : ℝ) <
      ((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944) := by
    rw [h2_eq]
    exact block_factor_gt (l := 2985 / 10000) 2 (by omega) hxg (by norm_num) (by norm_num)
  have hgU : ((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944) <
      (2990 / 10000 : ℝ) := by
    rw [h2_eq]
    exact block_factor_lt (u := 2990 / 10000) 2 (by omega) hxg (by norm_num) (by norm_num)
  have hrateG : (0 : ℝ) < (177 / 10 : ℝ) / 1944 := by norm_num
  have hrateG820 : (0 : ℝ) < (177 / 10 : ℝ) / 1944 * 820 := by norm_num
  have hg_thresh820_lo : (2225 / 1000 : ℝ) <
      (((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944)) *
        ((177 / 10 : ℝ) / 1944 * 820) := by
    have hm := mul_lt_mul_of_pos_right hgL hrateG820
    have hnum : (2225 / 1000 : ℝ) < (2985 / 10000 : ℝ) * ((177 / 10 : ℝ) / 1944 * 820) := by
      norm_num
    linarith only [hm, hnum]
  have hg_thresh820_hi :
      (((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944)) *
        ((177 / 10 : ℝ) / 1944 * 820) < (2235 / 1000 : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hgU hrateG820
    have hnum : (2990 / 10000 : ℝ) * ((177 / 10 : ℝ) / 1944 * 820) < (2235 / 1000 : ℝ) := by
      norm_num
    linarith only [hm, hnum]
  have hg_thresh_lt :
      (((1 + (8762 : ℝ) / 1944) ^ (1 / 2 : ℝ) - 1) / ((8762 : ℝ) / 1944)) *
        ((177 / 10 : ℝ) / 1944) < (306 / 10 : ℝ) / 8762 := by
    have hm := mul_lt_mul_of_pos_right hgU hrateG
    have hnum : (2990 / 10000 : ℝ) * ((177 / 10 : ℝ) / 1944) < (306 / 10 : ℝ) / 8762 := by
      norm_num
    linarith only [hm, hnum]
  have hg_z_rise : Z_alpha (177 / 10) 1944 (1 / 2) <
      Z_alpha ((177 / 10) + 306 / 10) (1944 + 8762) (1 / 2) :=
    (prop_alpha_discrete_iff (W := (177 / 10 : ℝ)) (ΔW := 306 / 10) (α := 1 / 2)
      (by norm_num : (0 : ℝ) < 1944) (by norm_num : (0 : ℝ) < 8762)).mpr hg_thresh_lt
  refine ⟨hriv, hker, hrj, hmad, hzero,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨hg_thresh820_lo, hg_thresh820_hi⟩, hg_thresh_lt, hg_z_rise⟩

/-! ### 15.18 Floored `Z_alpha`, Empirical Bayes Bounded-Rate Convergence, Direct SNR Ratio, Two-Way First-Order Rounding, Ohtani, & Remaining Appendix F/Sec. 6 Worked Examples -/

/-- Eq. (4) (`eq:family`): floored `Z_alpha_floored W N 0 = W` unconditionally. -/
theorem z_alpha_floored_zero (W N : ℝ) : Z_alpha_floored W N 0 = W := by
  unfold Z_alpha_floored
  exact z_alpha_zero W (max N 1)

/-- Eq. (4) (`eq:family`): for `N ≥ 1`, `Z_alpha_floored W N 1 = W / N`. -/
theorem z_alpha_floored_one {W N : ℝ} (hN : 1 ≤ N) : Z_alpha_floored W N 1 = W / N := by
  rw [z_alpha_floored_of_one_le hN, z_alpha_one]

/-- Eq. (4) (`eq:family`): for `W ≥ 0` and `N ≥ 1`, `Z_alpha_floored` is the weighted geometric
mean `W^(1 - α) * (W / N)^α`. -/
theorem z_alpha_floored_weighted_geom_mean {W N α : ℝ} (hW : 0 ≤ W) (hN : 1 ≤ N) :
    Z_alpha_floored W N α = W ^ (1 - α) * (W / N) ^ α := by
  rw [z_alpha_floored_of_one_le hN]
  exact z_alpha_weighted_geom_mean hW (by linarith)

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): derivative on `[1, ∞)` directly for the floored
definition `Z_alpha_floored` of Eq. (4), assuming only right-differentiability (`HasDerivWithinAt`
on `Ici 1`) at `N = 1`. -/
theorem prop_alpha_floored_hasDerivWithinAt {W : ℝ → ℝ} {r_marg N α : ℝ}
    (hW : HasDerivWithinAt W r_marg (Ici 1) N) (hN : 1 ≤ N) :
    HasDerivWithinAt (fun n => Z_alpha_floored (W n) n α)
      (N ^ (-α) * (r_marg - α * (W N / N))) (Ici 1) N := by
  exact (prop_alpha_hasDerivWithinAt_aux (α := α) hW (by linarith : 0 < N)).congr
    (fun _ hn => z_alpha_floored_of_one_le hn) (z_alpha_floored_of_one_le hN)

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): discrete-block threshold equivalence directly for
`Z_alpha_floored` when `N ≥ 1` and `ΔN > 0`. -/
theorem prop_alpha_floored_discrete_iff {W N ΔW ΔN α : ℝ} (hN : 1 ≤ N) (hΔN : 0 < ΔN) :
    Z_alpha_floored (W + ΔW) (N + ΔN) α > Z_alpha_floored W N α ↔
      ΔW / ΔN > (((1 + ΔN / N) ^ α - 1) / (ΔN / N)) * (W / N) := by
  rw [z_alpha_floored_of_one_le (by linarith : 1 ≤ N + ΔN), z_alpha_floored_of_one_le hN]
  exact prop_alpha_discrete_iff (by linarith) hΔN

/-- Sec. 1 Eq. (3): exact difference `r_EB - W/N = N₀ (r₀ - W/N) / (N + N₀)`. -/
theorem r_EB_sub_rate_eq {W N N₀ r₀ : ℝ} (hN : 0 < N) (hN₀ : 0 ≤ N₀) :
    r_EB W N N₀ r₀ - W / N = N₀ * (r₀ - W / N) / (N + N₀) := by
  have hsum : N + N₀ ≠ 0 := (by linarith : 0 < N + N₀).ne'
  unfold r_EB
  field_simp [hN.ne', hsum]
  ring

/-- Sec. 1 (`sec:intro`): for any career whose rate `W(N)/N` stays bounded as `N → ∞`,
`r_EB - W(N)/N → 0` (even without assuming `W(N)/N` converges). -/
theorem r_EB_sub_rate_tendsto_zero {W : ℝ → ℝ} {N₀ r₀ M : ℝ} (hN₀ : 0 ≤ N₀)
    (hM : ∀ᶠ N : ℝ in atTop, |W N / N| ≤ M) :
    Tendsto (fun N => r_EB (W N) N N₀ r₀ - W N / N) atTop (𝓝 0) := by
  let C : ℝ := N₀ * (|r₀| + M)
  have hbound : ∀ᶠ N : ℝ in atTop, ‖r_EB (W N) N N₀ r₀ - W N / N‖ ≤ C / N := by
    filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with N hMN hN
    rw [r_EB_sub_rate_eq hN hN₀, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hN₀,
        abs_of_pos (by linarith : 0 < N + N₀)]
    have hnum : N₀ * |r₀ - W N / N| ≤ C := by
      refine mul_le_mul_of_nonneg_left ?_ hN₀
      exact (abs_sub r₀ (W N / N)).trans (by linarith [hMN])
    have hCnn : 0 ≤ C := by
      have hMnn : 0 ≤ M := (abs_nonneg _).trans hMN
      dsimp [C]; positivity
    calc N₀ * |r₀ - W N / N| / (N + N₀)
        ≤ C / (N + N₀) := div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ C / N := div_le_div_of_nonneg_left hCnn hN (by linarith)
  have htend : Tendsto (fun N : ℝ => C / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero_norm' hbound htend

section FrequentistSNR

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Proposition 3 (`prop:frequentist`, Eq. 8): direct signal-to-noise ratio `E[Z_α]/SD(Z_α) = r√n/σ`
on the random per-event values `w : Fin n → Ω → ℝ`. -/
theorem prop_frequentist_random_snr {n : ℕ} (hn : 0 < n) (w : Fin n → Ω → ℝ)
    {r σ α : ℝ} (hσ : 0 < σ) (hL2 : ∀ i, MemLp (w i) 2 μ)
    (hmean : ∀ i, ∫ ω, w i ω ∂μ = r)
    (hvar : ∀ i, variance (w i) μ = σ ^ 2)
    (huncorr : ∀ i j, i ≠ j → cov[w i, w j; μ] = 0) :
    (∫ ω, Z_alpha (∑ i, w i ω) (n : ℝ) α ∂μ) /
      Real.sqrt (variance (fun ω => Z_alpha (∑ i, w i ω) (n : ℝ) α) μ) =
      r * Real.sqrt (n : ℝ) / σ := by
  have hint : ∀ i, Integrable (w i) μ := fun i => (hL2 i).integrable one_le_two
  rw [prop_frequentist_mean hn w hint hmean, prop_frequentist_sd hn w hσ hL2 hvar huncorr]
  exact prop_frequentist_snr hσ.ne' (Nat.cast_pos.mpr hn)

end FrequentistSNR

/-- Section 6 & Appendix H (`app:uncert`): first-order directional rounding bound for `Z_{α,2D}`
away from the cancellation locus `I_twoway = 0` across all orthants:
`|Df(W)(δ₁, δ₂)| ≤ ((|W_pos|/PA)^(γ-1) |Z|^(1-γ)) |δ₁| + ((|W_pitch|/BF)^(γ-1) |Z|^(1-γ)) |δ₂|`. -/
theorem app_h_twoway_first_order_bound {W_pos PA W_pitch BF α δ₁ δ₂ : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (hPA : 0 < PA) (hBF : 0 < BF)
    (hI : I_twoway W_pos PA W_pitch BF α ≠ 0) :
    let D : ℝ := |Z_twoway W_pos PA W_pitch BF α|
    let g₁ : ℝ := (|W_pos| / PA) ^ (gamma α - 1) * D ^ (1 - gamma α)
    let g₂ : ℝ := (|W_pitch| / BF) ^ (gamma α - 1) * D ^ (1 - gamma α)
    |fderiv ℝ (fun w : ℝ × ℝ => Z_twoway w.1 PA w.2 BF α) (W_pos, W_pitch) (δ₁, δ₂)| ≤
      g₁ * |δ₁| + g₂ * |δ₂| := by
  intro D g₁ g₂
  rw [(Z_twoway_hasFDerivAt h0 h1 hPA hBF hI).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hg1a : 0 ≤ (|W_pos| / PA) ^ (gamma α - 1) := by positivity
  have hg1b : 0 ≤ D ^ (1 - gamma α) := by positivity
  have hg2 : 0 ≤ g₂ := by dsimp [g₂]; positivity
  calc |g₁ * δ₁ + g₂ * δ₂|
      ≤ |g₁ * δ₁| + |g₂ * δ₂| := abs_add_le _ _
    _ = g₁ * |δ₁| + g₂ * |δ₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hg1a, abs_of_nonneg hg1b,
          abs_of_nonneg hg2]

/-- Section 6.4 (`sec:twoway_empirical`): Shohei Ohtani (`38.4 WAR` in `4,947 PA`, `19.4 WAR` in
`2,479 BF`) has batting and pitching rates differing by less than `1%`, coordinate scores
`Z_{1/5, pos} ≈ 7.01` and `Z_{1/5, pitch} ≈ 4.06`, and both pooled (`Z_{1/5, pool}`) and
two-coordinate (`Z_{1/5, 2D}`) percentage boosts equal to `+38.8%` (with `Z_pool < Z_{2D}`). -/
theorem paper_ohtani_worked_example :
    (|(194 / 10 : ℝ) / 2479 - (384 / 10 : ℝ) / 4947| / ((384 / 10 : ℝ) / 4947) < (1 / 100 : ℝ)) ∧
    (|(194 / 10 : ℝ) / 2479 - (384 / 10 : ℝ) / 4947| / ((194 / 10 : ℝ) / 2479) < (1 / 100 : ℝ)) ∧
    ((7005 / 1000 : ℝ) < Z_alpha (384 / 10) 4947 (1 / 5) ∧
      Z_alpha (384 / 10) 4947 (1 / 5) < (7015 / 1000 : ℝ)) ∧
    ((4055 / 1000 : ℝ) < Z_alpha (194 / 10) 2479 (1 / 5) ∧
      Z_alpha (194 / 10) 2479 (1 / 5) < (4065 / 1000 : ℝ)) ∧
    ((3875 / 10000 : ℝ) < (Z_pool (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
        Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) ∧
      (Z_pool (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
        Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) < (3885 / 10000 : ℝ)) ∧
    ((3875 / 10000 : ℝ) < (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
        Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) ∧
      (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
        Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) < (3885 / 10000 : ℝ)) ∧
    Z_pool (384 / 10) 4947 (194 / 10) 2479 (1 / 5) <
      Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 5) := by
  have h5_eq : (1 / 5 : ℝ) = ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by norm_num
  have hZ1_pos : (0 : ℝ) < Z_alpha (384 / 10) 4947 (1 / 5) := by unfold Z_alpha; positivity
  have hZ2_pos : (0 : ℝ) < Z_alpha (194 / 10) 2479 (1 / 5) := by unfold Z_alpha; positivity
  have hZ1_lo := z_fifth_gt (W := 384 / 10) (N := 4947) (l := 7005 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hZ1_hi := z_fifth_lt (W := 384 / 10) (N := 4947) (u := 7015 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hZ2_lo := z_fifth_gt (W := 194 / 10) (N := 2479) (l := 4055 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hZ2_hi := z_fifth_lt (W := 194 / 10) (N := 2479) (u := 4065 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hZ2_le_Z1 : Z_alpha (194 / 10) 2479 (1 / 5) ≤ Z_alpha (384 / 10) 4947 (1 / 5) := by
    linarith only [hZ1_lo, hZ2_hi]
  have hpool_eq : (Z_pool (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
      Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) =
      (((384 / 10 : ℝ) + 194 / 10) / (384 / 10)) /
        ((1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ)) - 1 := by
    unfold Z_pool Z_alpha
    have hrat : ((4947 : ℝ) + 2479) ^ (1 / 5 : ℝ) =
        (4947 : ℝ) ^ (1 / 5 : ℝ) * (1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      congr 1; ring
    rw [hrat]
    have hp1 : (4947 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hp2 : (1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hp1, hp2]
  have hden_lo : (10846 / 10000 : ℝ) < (1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ) := by
    rw [h5_eq]; exact lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hden_hi : (1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ) < (10847 / 10000 : ℝ) := by
    rw [h5_eq]; exact rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hden_pos : 0 < (1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpool_lo : (3875 / 10000 : ℝ) < (Z_pool (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
      Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) := by
    rw [hpool_eq]
    have h1' : (13875 / 10000 : ℝ) < (((384 / 10 : ℝ) + 194 / 10) / (384 / 10)) /
        (1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ) := by
      rw [lt_div_iff₀ hden_pos]
      have hm := mul_lt_mul_of_pos_left hden_hi (by norm_num : (0 : ℝ) < 13875 / 10000)
      linarith only [hm, show (13875 / 10000 : ℝ) * (10847 / 10000) <
        ((384 / 10 : ℝ) + 194 / 10) / (384 / 10) by norm_num]
    linarith only [h1']
  have hpool_hi : (Z_pool (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
      Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) < (3885 / 10000 : ℝ) := by
    rw [hpool_eq]
    have h1' : (((384 / 10 : ℝ) + 194 / 10) / (384 / 10)) /
        (1 + (2479 : ℝ) / 4947) ^ (1 / 5 : ℝ) < (13885 / 10000 : ℝ) := by
      rw [div_lt_iff₀ hden_pos]
      have hm := mul_lt_mul_of_pos_left hden_lo (by norm_num : (0 : ℝ) < 13885 / 10000)
      linarith only [hm, show ((384 / 10 : ℝ) + 194 / 10) / (384 / 10) <
        (13885 / 10000 : ℝ) * (10846 / 10000) by norm_num]
    linarith only [h1']
  have hr2d_exact := (twoway_pos_ratio_exact (W₁ := 384 / 10) (N₁ := 4947)
    (W₂ := 194 / 10) (N₂ := 2479) (α := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    hZ1_pos hZ2_pos.le hZ2_le_Z1).1
  have hg5 : gamma (1 / 5 : ℝ) = 5 / 4 := by unfold gamma; norm_num
  have h1g5 : (1 : ℝ) / gamma (1 / 5 : ℝ) = 4 / 5 := by rw [hg5]; norm_num
  have hρ_eq : Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5) =
      ((194 / 10 : ℝ) / (384 / 10)) * ((4947 : ℝ) / 2479) ^ (1 / 5 : ℝ) := by
    unfold Z_alpha
    rw [Real.div_rpow (by norm_num) (by norm_num)]
    have hp1 : (4947 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hp2 : (2479 : ℝ) ^ (1 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hp1, hp2]
  have hy_lo : (11481 / 10000 : ℝ) < ((4947 : ℝ) / 2479) ^ (1 / 5 : ℝ) := by
    rw [h5_eq]; exact lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hy_hi : ((4947 : ℝ) / 2479) ^ (1 / 5 : ℝ) < (11482 / 10000 : ℝ) := by
    rw [h5_eq]; exact rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hρ_lo : ((194 / 10 : ℝ) / (384 / 10)) * (11481 / 10000 : ℝ) <
      Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5) := by
    rw [hρ_eq]
    exact mul_lt_mul_of_pos_left hy_lo (by norm_num)
  have hρ_hi : Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5) <
      ((194 / 10 : ℝ) / (384 / 10)) * (11482 / 10000 : ℝ) := by
    rw [hρ_eq]
    exact mul_lt_mul_of_pos_left hy_hi (by norm_num)
  have hρ_pow_lo : (5061 / 10000 : ℝ) <
      (Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5)) ^ gamma (1 / 5) := by
    rw [hg5, show (5 / 4 : ℝ) = ((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num]
    calc (5061 / 10000 : ℝ)
        < (((194 / 10 : ℝ) / (384 / 10)) * (11481 / 10000 : ℝ)) ^ (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) :=
          lt_rpow_div_nat 5 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
      _ < _ := Real.rpow_lt_rpow (by norm_num) hρ_lo (by norm_num)
  have hρ_pow_hi :
      (Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5)) ^ gamma (1 / 5) <
        (5063 / 10000 : ℝ) := by
    rw [hg5, show (5 / 4 : ℝ) = ((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num]
    calc (Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5)) ^
          (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))
        < (((194 / 10 : ℝ) / (384 / 10)) * (11482 / 10000 : ℝ)) ^ (((5 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow (div_nonneg hZ2_pos.le hZ1_pos.le) hρ_hi (by norm_num)
      _ < (5063 / 10000 : ℝ) :=
          rpow_div_nat_lt 5 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hfac_lo : (13875 / 10000 : ℝ) <
      (1 + (Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5)) ^ gamma (1 / 5)) ^
        (1 / gamma (1 / 5)) := by
    rw [h1g5, show (4 / 5 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
    calc (13875 / 10000 : ℝ)
        < (1 + (5061 / 10000 : ℝ)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          lt_rpow_div_nat 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
      _ < _ := Real.rpow_lt_rpow (by norm_num) (by linarith only [hρ_pow_lo]) (by norm_num)
  have hfac_hi :
      (1 + (Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5)) ^ gamma (1 / 5)) ^
        (1 / gamma (1 / 5)) < (13885 / 10000 : ℝ) := by
    rw [h1g5, show (4 / 5 : ℝ) = ((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
    calc (1 + (Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5)) ^ gamma (1 / 5)) ^
          (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))
        < (1 + (5063 / 10000 : ℝ)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow (by positivity) (by linarith only [hρ_pow_hi]) (by norm_num)
      _ < (13885 / 10000 : ℝ) :=
          rpow_div_nat_lt 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hr2d_boost : (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 5) -
      Z_alpha (384 / 10) 4947 (1 / 5)) / Z_alpha (384 / 10) 4947 (1 / 5) =
      (1 + (Z_alpha (194 / 10) 2479 (1 / 5) / Z_alpha (384 / 10) 4947 (1 / 5)) ^ gamma (1 / 5)) ^
        (1 / gamma (1 / 5)) - 1 := by
    rw [hr2d_exact, sub_div, mul_div_cancel_left₀ _ hZ1_pos.ne', div_self hZ1_pos.ne']
  have hlt_radon : Z_pool (384 / 10) 4947 (194 / 10) 2479 (1 / 5) <
      Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 5) := by
    have hle := twoway_ge_zpool_all_alpha (W_pos := 384 / 10) (PA := 4947)
      (W_pitch := 194 / 10) (BF := 2479) (α := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hrate := (twoway_eq_zpool_iff (W_pos := 384 / 10) (PA := 4947)
      (W_pitch := 194 / 10) (BF := 2479) (α := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp heq.symm
    norm_num at hrate
  refine ⟨by norm_num, by norm_num, ⟨hZ1_lo, hZ1_hi⟩, ⟨hZ2_lo, hZ2_hi⟩,
    ⟨hpool_lo, hpool_hi⟩, ⟨by rw [hr2d_boost]; linarith only [hfac_lo],
      by rw [hr2d_boost]; linarith only [hfac_hi]⟩, hlt_radon⟩

/-- Appendix F (`app:units`): Paul Skenes, Dwight Gooden, and Tim Lincecum checkpoint
arithmetic and Lincecum's decline-phase Proposition 1 decrease. -/
theorem paper_skenes_gooden_lincecum_examples :
    -- Paul Skenes (17.1 WAR in 1,959 BF)
    ((7155 / 1000 : ℝ) < (171 / 10 : ℝ) / 1959 * 820 ∧
      (171 / 10 : ℝ) / 1959 * 820 < (7165 / 1000 : ℝ)) ∧
    ((3855 / 10000 : ℝ) < Z_alpha (171 / 10) 1959 (1 / 2) ∧
      Z_alpha (171 / 10) 1959 (1 / 2) < (3865 / 10000 : ℝ)) ∧
    ((3745 / 1000 : ℝ) < Z_alpha (171 / 10) 1959 (1 / 5) ∧
      Z_alpha (171 / 10) 1959 (1 / 5) < (3755 / 1000 : ℝ)) ∧
    -- Dwight Gooden (1984-85 rate, 5-yr checkpoint, and final summed vs published career)
    ((7465 / 1000 : ℝ) < (177 / 10 : ℝ) / 1944 * 820 ∧
      (177 / 10 : ℝ) / 1944 * 820 < (7475 / 1000 : ℝ)) ∧
    ((4265 / 10000 : ℝ) < Z_alpha (293 / 10) 4718 (1 / 2) ∧
      Z_alpha (293 / 10) 4718 (1 / 2) < (4275 / 10000 : ℝ)) ∧
    ((4465 / 10000 : ℝ) < Z_alpha (484 / 10) 11705 (1 / 2) ∧
      Z_alpha (484 / 10) 11705 (1 / 2) < (4475 / 10000 : ℝ)) ∧
    ((4455 / 10000 : ℝ) < Z_alpha (482 / 10) 11705 (1 / 2) ∧
      Z_alpha (482 / 10) 11705 (1 / 2) < (4465 / 10000 : ℝ)) ∧
    -- Tim Lincecum (3-yr, 5-yr peak, and 5-yr decline block totaling -4.6 WAR in 2,872 BF)
    ((3525 / 10000 : ℝ) < Z_alpha (175 / 10) 2451 (1 / 2) ∧
      Z_alpha (175 / 10) 2451 (1 / 2) < (3535 / 10000 : ℝ)) ∧
    ((4725 / 1000 : ℝ) < (245 / 10 : ℝ) / 4248 * 820 ∧
      (245 / 10 : ℝ) / 4248 * 820 < (4735 / 1000 : ℝ)) ∧
    ((3755 / 10000 : ℝ) < Z_alpha (245 / 10) 4248 (1 / 2) ∧
      Z_alpha (245 / 10) 4248 (1 / 2) < (3765 / 10000 : ℝ)) ∧
    ((245 / 10 : ℝ) + (-(46 / 10)) = 199 / 10 ∧ (4248 : ℕ) + 2872 = 7120) ∧
    ((2355 / 10000 : ℝ) < Z_alpha (199 / 10) 7120 (1 / 2) ∧
      Z_alpha (199 / 10) 7120 (1 / 2) < (2365 / 10000 : ℝ)) ∧
    Z_alpha ((245 / 10 : ℝ) + (-(46 / 10) / 2872) * 2872) (4248 + 2872) (1 / 2) <
      Z_alpha (245 / 10) 4248 (1 / 2) := by
  have hlin_dec := prop_alpha_discrete_nonpos_lt (W := (245 / 10 : ℝ)) (N := 4248)
    (ΔN := 2872) (α := 1 / 2) (r_marg := -(46 / 10) / 2872)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_fifth_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_fifth_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨z_half_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      z_half_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    hlin_dec⟩

/-- Section 6 & 6.1 (`sec:empirical`, `sec:hitters`):
* Ruth (`162.3 WAR`, `10,628 PA`) vs. Bonds (`162.8 WAR`, `12,606 PA`): `1,978` PA difference,
  `Z_{1/5}` scores `25.41` vs. `24.63` (gap `0.78`);
* Josh Gibson (`41.1 WAR` in `2,683 PA`, `-0.2 WAR` in `10 BF`): unified `Z_{1/5, 2D} ≈ 8.44`
  and first-order `±0.05 WAR` rounding sensitivity `≈ 0.021` (in `(0.0213, 0.0215)`). -/
theorem paper_ruth_bonds_z_fifth_and_gibson_bound :
    ((12606 : ℕ) - 10628 = 1978) ∧
    ((25410 / 1000 : ℝ) < Z_alpha (1623 / 10) 10628 (1 / 5) ∧
      Z_alpha (1623 / 10) 10628 (1 / 5) < (25415 / 1000 : ℝ)) ∧
    ((24630 / 1000 : ℝ) < Z_alpha (1628 / 10) 12606 (1 / 5) ∧
      Z_alpha (1628 / 10) 12606 (1 / 5) < (24635 / 1000 : ℝ)) ∧
    ((775 / 1000 : ℝ) < Z_alpha (1623 / 10) 10628 (1 / 5) - Z_alpha (1628 / 10) 12606 (1 / 5) ∧
      Z_alpha (1623 / 10) 10628 (1 / 5) - Z_alpha (1628 / 10) 12606 (1 / 5) < (785 / 1000 : ℝ)) ∧
    ((8435 / 1000 : ℝ) < Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) ∧
      Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) < (8445 / 1000 : ℝ)) ∧
    (let Z := |Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)|
     let rb := (5 / 100 : ℝ) *
       (((|(411 / 10 : ℝ)| / 2683) ^ (gamma (1 / 5) - 1) +
         (|(-(2 / 10 : ℝ))| / 10) ^ (gamma (1 / 5) - 1)) * Z ^ (1 - gamma (1 / 5)))
     (213 / 10000 : ℝ) < rb ∧ rb < (215 / 10000 : ℝ)) := by
  have hr_lo := z_fifth_gt (W := 1623 / 10) (N := 10628) (l := 25410 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr_hi := z_fifth_lt (W := 1623 / 10) (N := 10628) (u := 25415 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_lo := z_fifth_gt (W := 1628 / 10) (N := 12606) (l := 24630 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb_hi := z_fifth_lt (W := 1628 / 10) (N := 12606) (u := 24635 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Gibson I_1, I_2, and I = I_1 - I_2
  have hg5 : gamma (1 / 5 : ℝ) = 5 / 4 := by unfold gamma; norm_num
  have h1g5 : (1 : ℝ) / gamma (1 / 5 : ℝ) = 4 / 5 := by rw [hg5]; norm_num
  have hI1_eq : signedPow (411 / 10 : ℝ) (gamma (1 / 5)) / (2683 : ℝ) ^ (gamma (1 / 5) - 1) =
      ((411 / 10 : ℝ) ^ (5 : ℕ) / 2683) ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) := by
    rw [hg5, signedPow_nonneg (by norm_num) (by norm_num), show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]
    have hpow : (411 / 10 : ℝ) ^ (5 / 4 : ℝ) = ((411 / 10 : ℝ) ^ (5 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (411 / 10 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow, ← Real.div_rpow (by positivity) (by norm_num)]
    norm_num
  have hI2_eq : signedPow (-(2 / 10 : ℝ)) (gamma (1 / 5)) / (10 : ℝ) ^ (gamma (1 / 5) - 1) =
      -(((2 / 10 : ℝ) ^ (5 : ℕ) / 10) ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) := by
    rw [hg5, signedPow_neg (by norm_num), show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num, neg_neg]
    have hpow : (2 / 10 : ℝ) ^ (5 / 4 : ℝ) = ((2 / 10 : ℝ) ^ (5 : ℕ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (2 / 10 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow, neg_div, ← Real.div_rpow (by positivity) (by norm_num)]
    norm_num
  have hI1_lo : (14455 / 1000 : ℝ) <
      signedPow (411 / 10 : ℝ) (gamma (1 / 5)) / (2683 : ℝ) ^ (gamma (1 / 5) - 1) := by
    rw [hI1_eq]
    exact lt_rpow_div_nat 1 4 (by norm_num) (by positivity) (by omega) (by norm_num)
  have hI1_hi :
      signedPow (411 / 10 : ℝ) (gamma (1 / 5)) / (2683 : ℝ) ^ (gamma (1 / 5) - 1) <
        (14460 / 1000 : ℝ) := by
    rw [hI1_eq]
    exact rpow_div_nat_lt 1 4 (by positivity) (by norm_num) (by omega) (by norm_num)
  have hI2_lo : -((76 / 1000 : ℝ)) <
      signedPow (-(2 / 10 : ℝ)) (gamma (1 / 5)) / (10 : ℝ) ^ (gamma (1 / 5) - 1) := by
    rw [hI2_eq, neg_lt_neg_iff]
    exact rpow_div_nat_lt 1 4 (by positivity) (by norm_num) (by omega) (by norm_num)
  have hI2_hi :
      signedPow (-(2 / 10 : ℝ)) (gamma (1 / 5)) / (10 : ℝ) ^ (gamma (1 / 5) - 1) <
        -(75 / 1000 : ℝ) := by
    rw [hI2_eq, neg_lt_neg_iff]
    exact lt_rpow_div_nat 1 4 (by norm_num) (by positivity) (by omega) (by norm_num)
  have hI_lo : (14379 / 1000 : ℝ) < I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) := by
    unfold I_twoway; linarith only [hI1_lo, hI2_lo]
  have hI_hi : I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) < (14385 / 1000 : ℝ) := by
    unfold I_twoway; linarith only [hI1_hi, hI2_hi]
  have hI_pos : 0 < I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) := by linarith only [hI_lo]
  have hZ_eq : Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) =
      (I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) := by
    unfold Z_twoway
    rw [signedPow_nonneg hI_pos.le (by rw [h1g5]; norm_num), h1g5]
    norm_num
  have hZ_lo : (8435 / 1000 : ℝ) < Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) := by
    rw [hZ_eq]
    calc (8435 / 1000 : ℝ)
        < (14379 / 1000 : ℝ) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          lt_rpow_div_nat 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
      _ < _ := Real.rpow_lt_rpow (by norm_num) hI_lo (by norm_num)
  have hZ_hi : Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) < (8445 / 1000 : ℝ) := by
    rw [hZ_eq]
    calc (I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))
        < (14385 / 1000 : ℝ) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow hI_pos.le hI_hi (by norm_num)
      _ < (8445 / 1000 : ℝ) :=
          rpow_div_nat_lt 4 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  refine ⟨by norm_num, ⟨hr_lo, hr_hi⟩, ⟨hb_lo, hb_hi⟩, ⟨by linarith only [hr_lo, hb_hi],
    by linarith only [hr_hi, hb_lo]⟩, ⟨hZ_lo, hZ_hi⟩, ?_⟩
  dsimp only
  have hZ_pos : 0 < Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5) := by linarith only [hZ_lo]
  rw [abs_of_pos hZ_pos]
  have hZpow_eq : (Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (1 - gamma (1 / 5)) =
      ((I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)))⁻¹ := by
    rw [hZ_eq, ← Real.rpow_mul hI_pos.le, hg5]
    have hexp : (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) * (1 - 5 / 4) =
        -(((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) := by norm_num
    rw [hexp, Real.rpow_neg hI_pos.le]
  have hI_15_lo : (1703 / 1000 : ℝ) <
      (I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) := by
    calc (1703 / 1000 : ℝ)
        < (14379 / 1000 : ℝ) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          lt_rpow_div_nat 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
      _ < _ := Real.rpow_lt_rpow (by norm_num) hI_lo (by norm_num)
  have hI_15_hi :
      (I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) <
        (1705 / 1000 : ℝ) := by
    calc (I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))
        < (14385 / 1000 : ℝ) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow hI_pos.le hI_hi (by norm_num)
      _ < (1705 / 1000 : ℝ) :=
          rpow_div_nat_lt 1 5 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hc1_lo : (351 / 1000 : ℝ) < (|(411 / 10 : ℝ)| / 2683) ^ (gamma (1 / 5) - 1) := by
    rw [hg5, show (5 / 4 : ℝ) - 1 = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num,
        abs_of_pos (by norm_num)]
    exact lt_rpow_div_nat 1 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hc1_hi : (|(411 / 10 : ℝ)| / 2683) ^ (gamma (1 / 5) - 1) < (353 / 1000 : ℝ) := by
    rw [hg5, show (5 / 4 : ℝ) - 1 = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num,
        abs_of_pos (by norm_num)]
    exact rpow_div_nat_lt 1 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hc2_lo : (376 / 1000 : ℝ) < (|(-(2 / 10 : ℝ))| / 10) ^ (gamma (1 / 5) - 1) := by
    rw [hg5, show (5 / 4 : ℝ) - 1 = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num,
        abs_neg, abs_of_pos (by norm_num)]
    exact lt_rpow_div_nat 1 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hc2_hi : (|(-(2 / 10 : ℝ))| / 10) ^ (gamma (1 / 5) - 1) < (377 / 1000 : ℝ) := by
    rw [hg5, show (5 / 4 : ℝ) - 1 = ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num,
        abs_neg, abs_of_pos (by norm_num)]
    exact rpow_div_nat_lt 1 4 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hinv_lo : (1000 / 1705 : ℝ) <
      ((I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)))⁻¹ := by
    rw [← one_div, show (1000 / 1705 : ℝ) = 1 / (1705 / 1000) by norm_num]
    exact one_div_lt_one_div_of_lt (by positivity) hI_15_hi
  have hinv_hi :
      ((I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)))⁻¹ <
        (1000 / 1703 : ℝ) := by
    rw [← one_div, show (1000 / 1703 : ℝ) = 1 / (1703 / 1000) by norm_num]
    exact one_div_lt_one_div_of_lt (by positivity) hI_15_lo
  rw [hZpow_eq]
  have hprod_lo : (727 / 1000 : ℝ) * (1000 / 1705 : ℝ) <
      ((|(411 / 10 : ℝ)| / 2683) ^ (gamma (1 / 5) - 1) +
        (|(-(2 / 10 : ℝ))| / 10) ^ (gamma (1 / 5) - 1)) *
      ((I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)))⁻¹ := by
    have hsum_lo : (727 / 1000 : ℝ) <
        (|(411 / 10 : ℝ)| / 2683) ^ (gamma (1 / 5) - 1) +
        (|(-(2 / 10 : ℝ))| / 10) ^ (gamma (1 / 5) - 1) := by linarith only [hc1_lo, hc2_lo]
    exact mul_lt_mul' hsum_lo.le hinv_lo (by norm_num) (by positivity)
  have hprod_hi :
      ((|(411 / 10 : ℝ)| / 2683) ^ (gamma (1 / 5) - 1) +
        (|(-(2 / 10 : ℝ))| / 10) ^ (gamma (1 / 5) - 1)) *
      ((I_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)) ^ (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)))⁻¹ <
      (730 / 1000 : ℝ) * (1000 / 1703 : ℝ) := by
    have hsum_hi :
        (|(411 / 10 : ℝ)| / 2683) ^ (gamma (1 / 5) - 1) +
        (|(-(2 / 10 : ℝ))| / 10) ^ (gamma (1 / 5) - 1) < (730 / 1000 : ℝ) := by
      linarith only [hc1_hi, hc2_hi]
    exact mul_lt_mul' hsum_hi.le hinv_hi (by positivity) (by positivity)
  refine ⟨by linarith only [hprod_lo, show (213 / 10000 : ℝ) < (5 / 100 : ℝ) * ((727 / 1000 : ℝ) * (1000 / 1705 : ℝ)) by norm_num],
    by linarith only [hprod_hi, show (5 / 100 : ℝ) * ((730 / 1000 : ℝ) * (1000 / 1703 : ℝ)) < (215 / 10000 : ℝ) by norm_num]⟩

private lemma twoway_fifth_opp_rat_bounds
    (w₁ n₁ w₂ n₂ i1_lo i1_hi i2_lo i2_hi z_lo z_hi : ℝ)
    (hw₁ : 0 < w₁ := by norm_num) (hn₁ : 0 < n₁ := by norm_num)
    (hw₂ : w₂ < 0 := by norm_num) (hn₂ : 0 < n₂ := by norm_num)
    (hi1_nn : 0 ≤ i1_lo := by norm_num)
    (hi1_lo : i1_lo ^ 4 < w₁ ^ 5 / n₁ := by norm_num)
    (hi1_hi : w₁ ^ 5 / n₁ < i1_hi ^ 4 := by norm_num)
    (hi1_hi_nn : 0 ≤ i1_hi := by norm_num)
    (hi2_lo_nonpos : i2_lo ≤ 0 := by norm_num)
    (hi2_hi_nonpos : i2_hi ≤ 0 := by norm_num)
    (hi2_lo : (-w₂) ^ 5 / n₂ < (-i2_lo) ^ 4 := by norm_num)
    (hi2_hi : (-i2_hi) ^ 4 < (-w₂) ^ 5 / n₂ := by norm_num)
    (hi_pos : 0 < i1_lo + i2_lo := by norm_num)
    (hz_lo_nn : 0 ≤ z_lo := by norm_num)
    (hz_lo : z_lo ^ 5 < (i1_lo + i2_lo) ^ 4 := by norm_num)
    (hz_hi : (i1_hi + i2_hi) ^ 4 < z_hi ^ 5 := by norm_num)
    (hz_hi_nn : 0 ≤ z_hi := by norm_num) :
    z_lo < Z_twoway w₁ n₁ w₂ n₂ (1 / 5) ∧ Z_twoway w₁ n₁ w₂ n₂ (1 / 5) < z_hi := by
  have hg5 : gamma (1 / 5 : ℝ) = 5 / 4 := by unfold gamma; norm_num
  have h1g5 : (1 : ℝ) / gamma (1 / 5 : ℝ) = 4 / 5 := by rw [hg5]; norm_num
  have hpos_pow : ∀ x n : ℝ, 0 < x → 0 < n →
      x ^ (gamma (1 / 5)) / n ^ (gamma (1 / 5) - 1) =
        (x ^ 5 / n) ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) := by
    intro x n hx hn
    rw [hg5, Real.div_rpow (pow_nonneg hx.le 5) hn.le, ← Real.rpow_natCast x 5,
        ← Real.rpow_mul hx.le]
    have hexp1 : ((5 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 5 / 4 := by norm_num
    have hexp2 : (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 5 / 4 - 1 := by norm_num
    rw [hexp1, hexp2]
  have hI1_eq : signedPow w₁ (gamma (1 / 5)) / n₁ ^ (gamma (1 / 5) - 1) =
      (w₁ ^ 5 / n₁) ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) := by
    rw [signedPow_nonneg hw₁.le (by rw [hg5]; norm_num)]
    exact hpos_pow w₁ n₁ hw₁ hn₁
  have hI2_eq : signedPow w₂ (gamma (1 / 5)) / n₂ ^ (gamma (1 / 5) - 1) =
      -(((-w₂) ^ 5 / n₂) ^ (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) := by
    rw [signedPow_neg hw₂, neg_div]
    congr 1
    exact hpos_pow (-w₂) n₂ (neg_pos.mpr hw₂) hn₂
  have hI1_lo : i1_lo < signedPow w₁ (gamma (1 / 5)) / n₁ ^ (gamma (1 / 5) - 1) := by
    rw [hI1_eq]
    exact lt_rpow_div_nat 1 4 hi1_nn (div_nonneg (pow_nonneg hw₁.le 5) hn₁.le) (by omega)
      (by simpa using hi1_lo)
  have hI1_hi : signedPow w₁ (gamma (1 / 5)) / n₁ ^ (gamma (1 / 5) - 1) < i1_hi := by
    rw [hI1_eq]
    exact rpow_div_nat_lt 1 4 (div_nonneg (pow_nonneg hw₁.le 5) hn₁.le) hi1_hi_nn (by omega)
      (by simpa using hi1_hi)
  have hI2_lo : i2_lo < signedPow w₂ (gamma (1 / 5)) / n₂ ^ (gamma (1 / 5) - 1) := by
    rw [hI2_eq, lt_neg]
    exact rpow_div_nat_lt 1 4 (div_nonneg (pow_nonneg (neg_nonneg.mpr hw₂.le) 5) hn₂.le)
      (neg_nonneg.mpr hi2_lo_nonpos) (by omega) (by simpa using hi2_lo)
  have hI2_hi : signedPow w₂ (gamma (1 / 5)) / n₂ ^ (gamma (1 / 5) - 1) < i2_hi := by
    rw [hI2_eq, neg_lt]
    exact lt_rpow_div_nat 1 4 (neg_nonneg.mpr hi2_hi_nonpos)
      (div_nonneg (pow_nonneg (neg_nonneg.mpr hw₂.le) 5) hn₂.le) (by omega)
      (by simpa using hi2_hi)
  have hI_lo : i1_lo + i2_lo < I_twoway w₁ n₁ w₂ n₂ (1 / 5) := by
    unfold I_twoway; linarith only [hI1_lo, hI2_lo]
  have hI_hi : I_twoway w₁ n₁ w₂ n₂ (1 / 5) < i1_hi + i2_hi := by
    unfold I_twoway; linarith only [hI1_hi, hI2_hi]
  have hI_pos : 0 < I_twoway w₁ n₁ w₂ n₂ (1 / 5) := lt_trans hi_pos hI_lo
  have hZ_eq : Z_twoway w₁ n₁ w₂ n₂ (1 / 5) =
      (I_twoway w₁ n₁ w₂ n₂ (1 / 5)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) := by
    unfold Z_twoway
    rw [signedPow_nonneg hI_pos.le (by rw [h1g5]; norm_num), h1g5]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hZ_eq]
    calc z_lo < (i1_lo + i2_lo) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          lt_rpow_div_nat 4 5 hz_lo_nn hi_pos.le (by omega) hz_lo
      _ < _ := Real.rpow_lt_rpow hi_pos.le hI_lo (by norm_num)
  · rw [hZ_eq]
    calc (I_twoway w₁ n₁ w₂ n₂ (1 / 5)) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ))
        < (i1_hi + i2_hi) ^ (((4 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow hI_pos.le hI_hi (by norm_num)
      _ < z_hi := rpow_div_nat_lt 4 5 (lt_trans hi_pos (by linarith [hI_lo, hI_hi])).le
          hz_hi_nn (by omega) hz_hi

/-- Section 6 & Table 11 (`sec:empirical`): exact nonlinear `(±0.05, ±0.05)` rounding checks for
Josh Gibson (`41.1 WAR / 2,683 PA`, `-0.2 WAR / 10 BF`) at `α = 1/5`:
* `(-0.05, -0.05)` gives `ΔZ_{1/5,2D} ∈ (-0.022, -0.0216)` (`-0.02168...`, so `0.0216 < |ΔZ| < 0.022`);
* `(+0.05, +0.05)` gives `ΔZ_{1/5,2D} ∈ (0.0209, 0.0210)` (strictly `< 0.021`). -/
theorem paper_gibson_exact_rounding_bounds :
    let Z0 := Z_twoway (411 / 10) 2683 (-(2 / 10)) 10 (1 / 5)
    let Zm := Z_twoway (411 / 10 - 5 / 100) 2683 (-(2 / 10) - 5 / 100) 10 (1 / 5)
    let Zp := Z_twoway (411 / 10 + 5 / 100) 2683 (-(2 / 10) + 5 / 100) 10 (1 / 5)
    (-(22 / 1000 : ℝ) < Zm - Z0 ∧ Zm - Z0 < -(216 / 10000 : ℝ)) ∧
    ((216 / 10000 : ℝ) < |Zm - Z0| ∧ |Zm - Z0| < (22 / 1000 : ℝ)) ∧
    ((209 / 10000 : ℝ) < Zp - Z0 ∧ Zp - Z0 < (21 / 1000 : ℝ)) ∧
    ((209 / 10000 : ℝ) < |Zp - Z0| ∧ |Zp - Z0| < (21 / 1000 : ℝ)) := by
  intro Z0 Zm Zp
  have hZ0 := twoway_fifth_opp_rat_bounds (411 / 10) 2683 (-(2 / 10)) 10
    (1445929 / 100000) (2891859 / 200000) (-(15043 / 200000)) (-(7521 / 100000))
    (105491 / 12500) (843929 / 100000)
  have hZm := twoway_fifth_opp_rat_bounds (411 / 10 - 5 / 100) 2683 (-(2 / 10) - 5 / 100) 10
    (1443731 / 100000) (2887463 / 200000) (-(9941 / 100000)) (-(19881 / 200000))
    (5261 / 625) (841761 / 100000)
  have hZp := twoway_fifth_opp_rat_bounds (411 / 10 + 5 / 100) 2683 (-(2 / 10) + 5 / 100) 10
    (2896257 / 200000) (1448129 / 100000) (-(10499 / 200000)) (-(5249 / 100000))
    (423013 / 50000) (846027 / 100000)
  have hm_lo : -(22 / 1000 : ℝ) < Zm - Z0 := by dsimp [Zm, Z0]; linarith only [hZm.1, hZ0.2]
  have hm_hi : Zm - Z0 < -(216 / 10000 : ℝ) := by dsimp [Zm, Z0]; linarith only [hZm.2, hZ0.1]
  have hp_lo : (209 / 10000 : ℝ) < Zp - Z0 := by dsimp [Zp, Z0]; linarith only [hZp.1, hZ0.2]
  have hp_hi : Zp - Z0 < (21 / 1000 : ℝ) := by dsimp [Zp, Z0]; linarith only [hZp.2, hZ0.1]
  have hm_neg : Zm - Z0 < 0 := by linarith only [hm_hi]
  have hp_pos : 0 < Zp - Z0 := by linarith only [hp_lo]
  refine ⟨⟨hm_lo, hm_hi⟩, ?_, ⟨hp_lo, hp_hi⟩, ?_⟩
  · rw [abs_of_neg hm_neg]; exact ⟨by linarith only [hm_hi], by linarith only [hm_lo]⟩
  · rw [abs_of_pos hp_pos]; exact ⟨hp_lo, hp_hi⟩

/-! ### 15.19 Exact χ²_2 Survival Formula, Null-Calibration Existence & Shrinkage Brackets, Multi-Season Concurrent Two-Way Bound, and Completeness Specializations -/

/-- Appendix B (`app:twoway`, Null calibration): exact `χ²_2` tail survival probability for two
independent centered Gaussian coordinates of variance `v > 0`:
`P((Z₁² + Z₂²)/σ² ≥ t) = exp(-t σ² / (2 v))` for every `σ > 0` and `t ≥ 0`. -/
theorem chi2_two_survival_eq (v : ℝ≥0) (hv : v ≠ 0) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} =
      ENNReal.ofReal (Real.exp (-t * σ ^ 2 / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let s : Set (ℝ × ℝ) := {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}
  have hs_meas : MeasurableSet s :=
    measurableSet_le measurable_const
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).div_const _)
  have hprod_wd : (gaussianReal 0 v).prod (gaussianReal 0 v) =
      volume.withDensity (fun p : ℝ × ℝ => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) := by
    rw [gaussianReal_of_var_ne_zero 0 hv,
        prod_withDensity (measurable_gaussianPDF 0 v) (measurable_gaussianPDF 0 v)]
    rfl
  rw [hprod_wd, withDensity_apply _ hs_meas]
  have h_prod_pdf : ∀ p : ℝ × ℝ,
      gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2 =
        (2 * π * (v : ℝ))⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * (v : ℝ))) := by
    intro p
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    rw [mul_mul_mul_comm, ← mul_inv, ← Real.sqrt_mul (by positivity),
        Real.sqrt_mul_self (by positivity), ← Real.exp_add,
        show -p.1 ^ 2 / (2 * (v : ℝ)) + -p.2 ^ 2 / (2 * (v : ℝ)) =
          -(p.1 ^ 2 + p.2 ^ 2) / (2 * (v : ℝ)) by ring]
  have hf_eq : (fun p : ℝ × ℝ => gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) =
      fun p => ENNReal.ofReal ((2 * π * (v : ℝ))⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * (v : ℝ)))) := by
    ext p
    change ENNReal.ofReal (gaussianPDFReal 0 v p.1) * ENNReal.ofReal (gaussianPDFReal 0 v p.2) = _
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v p.1), h_prod_pdf p]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (2 * π * (v : ℝ))⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * (v : ℝ)))) volume := by
    have h := (integrable_gaussianPDFReal 0 v).mul_prod (integrable_gaussianPDFReal 0 v)
    convert h using 1
    ext p; exact (h_prod_pdf p).symm
  rw [hf_eq, ← ofReal_integral_eq_lintegral_ofReal hint_prod.integrableOn
      (ae_of_all _ fun _ => by positivity)]
  congr 1
  rw [← integral_indicator hs_meas, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hpol :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          p.1 • s.indicator (fun q : ℝ × ℝ =>
            (2 * π * (v : ℝ))⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / (2 * (v : ℝ)))) (polarCoord.symm p)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          (Ici (Real.sqrt t * σ)).indicator (fun r : ℝ => r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) p.1 *
            (fun _ : ℝ => (2 * π * (v : ℝ))⁻¹) p.2 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
    have hr_pos : 0 < p.1 := hp.1
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    have hmem : polarCoord.symm p ∈ s ↔ p.1 ∈ Ici (Real.sqrt t * σ) := by
      simp only [s, Set.mem_setOf_eq, polarCoord_symm_apply, hsq, Set.mem_Ici]
      rw [le_div_iff₀ (sq_pos_of_pos hσ)]
      have hR_nn : 0 ≤ Real.sqrt t * σ := by positivity
      have hsq_eq : t * σ ^ 2 = (Real.sqrt t * σ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht]
      rw [hsq_eq, sq_le_sq, abs_of_pos hr_pos, abs_of_nonneg hR_nn]
    by_cases hp_in : p.1 ∈ Ici (Real.sqrt t * σ)
    · rw [Set.indicator_of_mem (hmem.mpr hp_in), Set.indicator_of_mem hp_in]
      simp only [polarCoord_symm_apply, smul_eq_mul, hsq]
      ring
    · rw [Set.indicator_of_notMem (fun h => hp_in (hmem.mp h)),
          Set.indicator_of_notMem hp_in, smul_zero, zero_mul]
  have hprod_split :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
          (Ici (Real.sqrt t * σ)).indicator (fun r : ℝ => r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) p.1 *
            (fun _ : ℝ => (2 * π * (v : ℝ))⁻¹) p.2) =
        (∫ r in Ioi (0 : ℝ), (Ici (Real.sqrt t * σ)).indicator
            (fun r : ℝ => r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) r) *
          (∫ _ in Ioo (-π) π, (2 * π * (v : ℝ))⁻¹) := by
    have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun r => (Ici (Real.sqrt t * σ)).indicator (fun r : ℝ => r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) r)
      (fun _ : ℝ => (2 * π * (v : ℝ))⁻¹) (Ioi 0) (Ioo (-π) π)
    rw [Measure.volume_eq_prod]
    exact h
  rw [hpol, hprod_split]
  have hθ : ∫ _ in Ioo (-π) π, (2 * π * (v : ℝ))⁻¹ = (v : ℝ)⁻¹ := by
    rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_nonneg]), smul_eq_mul]
    have hpi_ne : π ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne, hv_pos.ne']
    ring_nf
  rw [hθ]
  let R : ℝ := Real.sqrt t * σ
  have hR_nn : 0 ≤ R := by positivity
  have hset_ae : (Ioi (0 : ℝ) ∩ Ici R : Set ℝ) =ᵐ[volume] (Ioi R : Set ℝ) := by
    rcases eq_or_lt_of_le hR_nn with hR0 | hRpos
    · rw [← hR0]
      have h1 : (Ioi (0 : ℝ) ∩ Ici (0 : ℝ) : Set ℝ) = Ioi (0 : ℝ) :=
        inter_eq_left.mpr fun _ hx => le_of_lt hx.out
      rw [h1]
    · have h1 : (Ioi (0 : ℝ) ∩ Ici R : Set ℝ) = Ici R :=
        inter_eq_right.mpr fun _ hx => hRpos.trans_le hx
      rw [h1]
      exact Ioi_ae_eq_Ici.symm
  have hr_eq :
      ∫ r in Ioi (0 : ℝ), (Ici R).indicator (fun r : ℝ => r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) r =
        (v : ℝ) * Real.exp (-t * σ ^ 2 / (2 * (v : ℝ))) := by
    rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset_ae]
    let b : ℝ := (2 * (v : ℝ))⁻¹
    have hb : 0 < b := by positivity
    have hint_r : IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) (Ioi R) volume := by
      have h_int := (integrable_mul_exp_neg_mul_sq hb).integrableOn (s := Ioi R)
      refine h_int.congr_fun (fun r _ => ?_) measurableSet_Ioi
      dsimp [b]; ring_nf
    have hderiv : ∀ r ∈ Ici R, HasDerivAt (fun x => -(v : ℝ) * Real.exp (-x ^ 2 / (2 * (v : ℝ))))
        (r * Real.exp (-r ^ 2 / (2 * (v : ℝ)))) r := by
      intro r _
      have hd_exp : HasDerivAt (fun x => Real.exp (-x ^ 2 / (2 * (v : ℝ))))
          (Real.exp (-r ^ 2 / (2 * (v : ℝ))) * (-(2 * r) / (2 * (v : ℝ)))) r := by
        have hd1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * (v : ℝ))) (-(2 * r) / (2 * (v : ℝ))) r := by
          convert (((hasDerivAt_pow 2 r).neg).div_const (2 * (v : ℝ))) using 1
          ring
        exact hd1.exp
      convert hd_exp.const_mul (-(v : ℝ)) using 1
      field_simp [hv_pos.ne']
    have htend : Tendsto (fun x : ℝ => -(v : ℝ) * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) := by
      have htend_exp : Tendsto (fun x : ℝ => Real.exp (-b * x ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
      have h_eq : (fun x : ℝ => -(v : ℝ) * Real.exp (-x ^ 2 / (2 * (v : ℝ)))) =
          fun x => -(v : ℝ) * Real.exp (-b * x ^ 2) := by
        ext x; dsimp [b]; ring_nf
      rw [h_eq]
      simpa using htend_exp.const_mul (-(v : ℝ))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_r htend, zero_sub]
    have hRsq : -R ^ 2 / (2 * (v : ℝ)) = -t * σ ^ 2 / (2 * (v : ℝ)) := by
      dsimp [R]; rw [mul_pow, Real.sq_sqrt ht]; ring
    rw [hRsq]
    ring
  rw [hr_eq]
  field_simp [hv_pos.ne']

/-- Appendix B (`app:twoway`, Null calibration): specialization of `chi2_two_survival_eq` to
`v = σ^2` giving `P((Z₁² + Z₂²)/σ² ≥ t) = exp(-t / 2)`. -/
theorem chi2_two_survival_sigma_sq_eq {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} =
      ENNReal.ofReal (Real.exp (-t / 2)) := by
  intro v
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  rw [chi2_two_survival_eq v hv_ne hσ ht]
  congr 1
  change Real.exp (-t * σ ^ 2 / (2 * σ ^ 2)) = Real.exp (-t / 2)
  congr 1
  field_simp [hσ.ne']

/-- Appendix B (`app:twoway`, Null calibration): unconditional existence of positive calibrated
two-sided `χ²_1` (`0 < t_2s`) and one-sided normal (`z_1s`) thresholds matching any `t > 0` tail
probability of `(Z₁² + Z₂²)/σ²`. -/
theorem chi2_calibration_exists (v : ℝ≥0) (hv : v ≠ 0) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    ∃ t_2s z_1s : ℝ, 0 < t_2s ∧
      (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t_2s ≤ p.1 ^ 2 / σ ^ 2} =
        (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} ∧
      gaussianReal 0 v {z | z_1s * σ ≤ z} =
        (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} := by
  let μ := gaussianReal 0 v
  let μp := μ.prod μ
  haveI : NoAtoms μ := noAtoms_gaussianReal hv
  let p_star : ℝ := (μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}).toReal
  have hp_eq : μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} =
      ENNReal.ofReal (Real.exp (-t * σ ^ 2 / (2 * (v : ℝ)))) :=
    chi2_two_survival_eq v hv hσ ht.le
  have hp_star_eq : p_star = Real.exp (-t * σ ^ 2 / (2 * (v : ℝ))) := by
    dsimp [p_star]
    rw [hp_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hp_pos : 0 < p_star := by rw [hp_star_eq]; exact Real.exp_pos _
  have hp_lt_one : p_star < 1 := by
    rw [hp_star_eq, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (sq_pos_of_pos hσ))
      (by positivity)
  let C : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hC_pos : 0 < C := by positivity
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ C := by
    intro x
    rw [gaussianPDFReal_def]
    dsimp [C]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hIco_le : ∀ {a b : ℝ}, a ≤ b → (μ (Ico a b)).toReal ≤ C * (b - a) := by
    intro a b hab
    have h1 : μ (Ico a b) ≤ ENNReal.ofReal (C * (b - a)) := by
      calc μ (Ico a b) = ∫⁻ x in Ico a b, gaussianPDF 0 v x := gaussianReal_apply 0 hv _
        _ ≤ ∫⁻ _ in Ico a b, ENNReal.ofReal C :=
            setLIntegral_mono' measurableSet_Ico fun x _ => ENNReal.ofReal_le_ofReal (hpdf_le x)
        _ = ENNReal.ofReal C * volume (Ico a b) := by simp
        _ = ENNReal.ofReal (C * (b - a)) := by
            rw [Real.volume_Ico, ← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_pos.le (sub_nonneg.mpr hab)) h1
  have hIcc_le : ∀ {a b : ℝ}, a ≤ b → (μ (Icc a b)).toReal ≤ C * (b - a) := by
    intro a b hab
    have hsub : Icc a b = Ico a b ∪ {b} := (Ico_union_right hab).symm
    have hle : μ (Icc a b) ≤ μ (Ico a b) := by
      calc μ (Icc a b) = μ (Ico a b ∪ {b}) := by rw [hsub]
        _ ≤ μ (Ico a b) + μ {b} := measure_union_le _ _
        _ = μ (Ico a b) := by simp
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans (hIco_le hab)
  have h_univ_real : (μ Set.univ).toReal = 1 := by
    rw [measure_univ, ENNReal.toReal_one]
  let S₁ : ℝ → ℝ := fun a => (μ (Ici a)).toReal
  have hS₁_diff : ∀ {a b : ℝ}, a ≤ b → 0 ≤ S₁ a - S₁ b ∧ S₁ a - S₁ b ≤ C * (b - a) := by
    intro a b hab
    have hsplit : Ici a = Ico a b ∪ Ici b := (Ico_union_Ici_eq_Ici hab).symm
    have hdisj : Disjoint (Ico a b) (Ici b) := Set.disjoint_left.mpr fun _ hx₁ hx₂ => not_lt_of_ge hx₂ hx₁.2
    have hm : μ (Ici a) = μ (Ico a b) + μ (Ici b) := by
      rw [hsplit, measure_union hdisj measurableSet_Ici]
    have hreal : S₁ a = (μ (Ico a b)).toReal + S₁ b := by
      dsimp [S₁]
      rw [hm, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    refine ⟨by linarith [ENNReal.toReal_nonneg (a := μ (Ico a b))], ?_⟩
    rw [hreal, add_sub_cancel_right]
    exact hIco_le hab
  have hS₁_cont : Continuous S₁ := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε / C, div_pos hε hC_pos, fun b hb => ?_⟩
    rw [Real.dist_eq] at hb ⊢
    rcases le_total a b with hab | hba
    · have hd := hS₁_diff hab
      have hba_lt : b - a < ε / C := by linarith [(abs_sub_lt_iff.mp hb).1]
      rw [abs_sub_comm, abs_of_nonneg hd.1]
      exact hd.2.trans_lt ((mul_lt_mul_of_pos_left hba_lt hC_pos).trans_eq (mul_div_cancel₀ _ hC_pos.ne'))
    · have hd := hS₁_diff hba
      have hab_lt : a - b < ε / C := by linarith [(abs_sub_lt_iff.mp hb).2]
      rw [abs_of_nonneg hd.1]
      exact hd.2.trans_lt ((mul_lt_mul_of_pos_left hab_lt hC_pos).trans_eq (mul_div_cancel₀ _ hC_pos.ne'))
  have htend_top : Tendsto S₁ atTop (𝓝 0) := by
    have hUnion : (⋃ n : ℕ, Iio (n : ℝ)) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
      exact exists_nat_gt x
    have hmono : Monotone (fun n : ℕ => Iio (n : ℝ)) := by
      intro m n hmn x hx
      exact lt_of_lt_of_le hx ((Nat.cast_le (α := ℝ)).mpr hmn)
    have ht : Tendsto (fun n : ℕ => μ (Iio (n : ℝ))) atTop (𝓝 (μ Set.univ)) := by
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    have htoReal : Tendsto (fun n : ℕ => (μ (Iio (n : ℝ))).toReal) atTop (𝓝 1) := by
      rw [← h_univ_real]
      exact (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht
    have hcompl : ∀ n : ℕ, S₁ (n : ℝ) = 1 - (μ (Iio (n : ℝ))).toReal := by
      intro n
      have hdisj : Disjoint (Iio (n : ℝ)) (Ici (n : ℝ)) := Iio_disjoint_Ici le_rfl
      have hun : Iio (n : ℝ) ∪ Ici (n : ℝ) = Set.univ := Iio_union_Ici
      have hsum : μ (Iio (n : ℝ)) + μ (Ici (n : ℝ)) = 1 := by
        rw [← measure_union hdisj measurableSet_Ici, hun, measure_univ]
      have hsum_real : (μ (Iio (n : ℝ))).toReal + S₁ (n : ℝ) = 1 := by
        dsimp [S₁]
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum]
        simp
      linarith
    have hS₁_nat : Tendsto (fun n : ℕ => S₁ (n : ℝ)) atTop (𝓝 0) := by
      simp_rw [hcompl]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htoReal
    rw [Metric.tendsto_atTop] at hS₁_nat ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hS₁_nat ε hε
    refine ⟨(N : ℝ), fun x hx => ?_⟩
    have h0 : 0 ≤ S₁ x := ENNReal.toReal_nonneg
    have hle : S₁ x ≤ S₁ (N : ℝ) := by linarith [(hS₁_diff hx).1]
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hN'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact hle.trans_lt hN'
  have htend_bot : Tendsto (fun x : ℝ => S₁ (-x)) atTop (𝓝 1) := by
    have hUnion : (⋃ n : ℕ, Ici (-(n : ℝ))) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    have hmono : Monotone (fun n : ℕ => Ici (-(n : ℝ))) := by
      intro m n hmn x hx
      exact le_trans (neg_le_neg ((Nat.cast_le (α := ℝ)).mpr hmn)) hx
    have ht : Tendsto (fun n : ℕ => S₁ (-(n : ℝ))) atTop (𝓝 1) := by
      rw [← h_univ_real]
      refine (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ?_
      rw [← hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    rw [Metric.tendsto_atTop] at ht ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨(N : ℝ), fun x hx => ?_⟩
    have hle1 : S₁ (-x) ≤ 1 := by
      have h1 : μ (Ici (-x)) ≤ μ Set.univ := measure_mono (subset_univ _)
      have h2 := ENNReal.toReal_mono (by simp) h1
      simpa [h_univ_real] using h2
    have hgeN : S₁ (-(N : ℝ)) ≤ S₁ (-x) := by
      have hx' : -x ≤ -(N : ℝ) := by linarith
      linarith [(hS₁_diff hx').1]
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_sub_lt_iff] at hN' ⊢
    constructor <;> linarith
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htend_top.eventually (Iio_mem_nhds hp_pos))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (htend_bot.eventually (Ioi_mem_nhds hp_lt_one))
  let M : ℝ := max (max M₁ M₂) 1
  have hM_le : -M ≤ M := by linarith [le_max_right (max M₁ M₂) 1]
  have hp_in_Icc : p_star ∈ Icc (S₁ M) (S₁ (-M)) :=
    ⟨(hM₁ M ((le_max_left M₁ M₂).trans (le_max_left _ _))).le,
     (hM₂ M ((le_max_right M₁ M₂).trans (le_max_left _ _))).le⟩
  obtain ⟨a₁, _, ha₁_eq⟩ := intermediate_value_Icc' hM_le hS₁_cont.continuousOn hp_in_Icc
  let z_1s : ℝ := a₁ / σ
  have hz1_eq : μ {z | z_1s * σ ≤ z} = μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} := by
    have ha_eq : z_1s * σ = a₁ := div_mul_cancel₀ a₁ hσ.ne'
    have hset : {z : ℝ | z_1s * σ ≤ z} = Ici a₁ := by ext z; simp [ha_eq]
    rw [hset]
    change μ (Ici a₁) = μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Ici a₁)), ← ENNReal.ofReal_toReal (measure_ne_top μp _)]
    exact congrArg ENNReal.ofReal ha₁_eq
  let S₂ : ℝ → ℝ := fun u => 1 - (μ (Ioo (-(u * σ)) (u * σ))).toReal
  have hS₂_eq_prob : ∀ u : ℝ, 0 ≤ u →
      μp {p | u ^ 2 ≤ p.1 ^ 2 / σ ^ 2} = ENNReal.ofReal (S₂ u) := by
    intro u hu
    have hprod_1 : μp {p | u ^ 2 ≤ p.1 ^ 2 / σ ^ 2} = μ {x | u ^ 2 ≤ x ^ 2 / σ ^ 2} := by
      have hset : {p : ℝ × ℝ | u ^ 2 ≤ p.1 ^ 2 / σ ^ 2} = {x : ℝ | u ^ 2 ≤ x ^ 2 / σ ^ 2} ×ˢ Set.univ := by
        ext p; simp
      dsimp [μp]
      rw [hset, Measure.prod_prod, measure_univ, mul_one]
    rw [hprod_1]
    have hset_x : {x : ℝ | u ^ 2 ≤ x ^ 2 / σ ^ 2} = (Ioo (-(u * σ)) (u * σ))ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt]
      rw [le_div_iff₀ (sq_pos_of_pos hσ), ← mul_pow, sq_le_sq, abs_of_nonneg (mul_nonneg hu hσ.le)]
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h) <;> linarith
      · rw [abs_of_neg (not_le.mp hx)]
        constructor
        · intro h; exact Or.inl (by linarith)
        · rintro (h | h) <;> linarith
    rw [hset_x, measure_compl measurableSet_Ioo (measure_ne_top μ _), measure_univ]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg]
  have hS₂_diff : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ ≤ u₂ →
      0 ≤ S₂ u₁ - S₂ u₂ ∧ S₂ u₁ - S₂ u₂ ≤ (2 * C * σ) * (u₂ - u₁) := by
    intro u₁ u₂ hu₁ hu12
    have ha₁ : -(u₂ * σ) ≤ -(u₁ * σ) := by nlinarith
    have ha₂ : u₁ * σ ≤ u₂ * σ := by nlinarith
    have hsub : Ioo (-(u₂ * σ)) (u₂ * σ) ⊆
        Ioo (-(u₁ * σ)) (u₁ * σ) ∪ (Icc (-(u₂ * σ)) (-(u₁ * σ)) ∪ Icc (u₁ * σ) (u₂ * σ)) := by
      intro x hx
      rcases lt_or_ge x (u₁ * σ) with hlt | hge
      · rcases lt_or_ge (-(u₁ * σ)) x with hgt | hle
        · exact Or.inl ⟨hgt, hlt⟩
        · exact Or.inr (Or.inl ⟨hx.1.le, hle⟩)
      · exact Or.inr (Or.inr ⟨hge, hx.2.le⟩)
    have hmono_oo : μ (Ioo (-(u₁ * σ)) (u₁ * σ)) ≤ μ (Ioo (-(u₂ * σ)) (u₂ * σ)) :=
      measure_mono (Ioo_subset_Ioo ha₁ ha₂)
    have hmono_real : (μ (Ioo (-(u₁ * σ)) (u₁ * σ))).toReal ≤ (μ (Ioo (-(u₂ * σ)) (u₂ * σ))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmono_oo
    refine ⟨by dsimp [S₂]; linarith, ?_⟩
    have hmeas_sum : μ (Ioo (-(u₂ * σ)) (u₂ * σ)) ≤
        μ (Ioo (-(u₁ * σ)) (u₁ * σ)) + (μ (Icc (-(u₂ * σ)) (-(u₁ * σ))) + μ (Icc (u₁ * σ) (u₂ * σ))) := by
      calc μ (Ioo (-(u₂ * σ)) (u₂ * σ))
          ≤ μ (Ioo (-(u₁ * σ)) (u₁ * σ) ∪ (Icc (-(u₂ * σ)) (-(u₁ * σ)) ∪ Icc (u₁ * σ) (u₂ * σ))) :=
            measure_mono hsub
        _ ≤ μ (Ioo (-(u₁ * σ)) (u₁ * σ)) + μ (Icc (-(u₂ * σ)) (-(u₁ * σ)) ∪ Icc (u₁ * σ) (u₂ * σ)) :=
            measure_union_le _ _
        _ ≤ μ (Ioo (-(u₁ * σ)) (u₁ * σ)) + (μ (Icc (-(u₂ * σ)) (-(u₁ * σ))) + μ (Icc (u₁ * σ) (u₂ * σ))) :=
            add_le_add le_rfl (measure_union_le _ _)
    have hne_top2 : μ (Icc (-(u₂ * σ)) (-(u₁ * σ))) + μ (Icc (u₁ * σ) (u₂ * σ)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have hreal_sum := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hne_top2⟩) hmeas_sum
    rw [ENNReal.toReal_add (measure_ne_top _ _) hne_top2,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal_sum
    have hb1 := hIcc_le ha₁
    have hb2 := hIcc_le ha₂
    dsimp [S₂]
    linarith
  have hS₂_cont : ContinuousOn S₂ (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro u₁ hu₁ ε hε
    have hK_pos : 0 < 2 * C * σ := by positivity
    refine ⟨ε / (2 * C * σ), div_pos hε hK_pos, fun u₂ hu₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total u₁ u₂ with h12 | h21
    · have hd := hS₂_diff hu₁ h12
      have hlt : u₂ - u₁ < ε / (2 * C * σ) := by linarith [(abs_sub_lt_iff.mp hdist).1]
      rw [abs_sub_comm, abs_of_nonneg hd.1]
      exact hd.2.trans_lt ((mul_lt_mul_of_pos_left hlt hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne'))
    · have hd := hS₂_diff hu₂ h21
      have hlt : u₁ - u₂ < ε / (2 * C * σ) := by linarith [(abs_sub_lt_iff.mp hdist).2]
      rw [abs_of_nonneg hd.1]
      exact hd.2.trans_lt ((mul_lt_mul_of_pos_left hlt hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne'))
  have hS₂_zero : S₂ 0 = 1 := by
    dsimp [S₂]
    have h0 : Ioo (-(0 * σ)) (0 * σ) = ∅ := by simp
    rw [h0, measure_empty, ENNReal.toReal_zero, sub_zero]
  have hUnion2 : (⋃ n : ℕ, Ioo (-(n : ℝ) * σ) ((n : ℝ) * σ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (|x| / σ)
    have hx : |x| < (n : ℝ) * σ := (div_lt_iff₀ hσ).mp hn
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hmono2 : Monotone (fun n : ℕ => Ioo (-(n : ℝ) * σ) ((n : ℝ) * σ)) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have ht2 : Tendsto (fun n : ℕ => S₂ (n : ℝ)) atTop (𝓝 0) := by
    have hm_tend : Tendsto (fun n : ℕ => (μ (Ioo (-(n : ℝ) * σ) ((n : ℝ) * σ))).toReal) atTop (𝓝 1) := by
      rw [← h_univ_real]
      refine (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ?_
      rw [← hUnion2]
      exact tendsto_measure_iUnion_atTop hmono2
    have heq : (fun n : ℕ => S₂ (n : ℝ)) = fun n : ℕ => 1 - (μ (Ioo (-(n : ℝ) * σ) ((n : ℝ) * σ))).toReal := by
      ext n; simp [S₂]
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm_tend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht2.eventually (Iio_mem_nhds hp_pos))
  let U : ℝ := max (N₀ : ℝ) 1
  have hU_pos : 0 < U := by positivity
  have hS₂_U_lt : S₂ U < p_star := by
    have hN₀_lt : S₂ (N₀ : ℝ) < p_star := hN₀ N₀ le_rfl
    have hle : S₂ U ≤ S₂ (N₀ : ℝ) := by
      linarith [(hS₂_diff (Nat.cast_nonneg N₀) (le_max_left (N₀ : ℝ) 1)).1]
    exact hle.trans_lt hN₀_lt
  have hS₂_cont_Icc : ContinuousOn S₂ (Icc 0 U) := hS₂_cont.mono Icc_subset_Ici_self
  obtain ⟨u₂, hu₂_mem, hu₂_eq⟩ := intermediate_value_Icc' hU_pos.le hS₂_cont_Icc ⟨hS₂_U_lt.le, hp_lt_one.le.trans hS₂_zero.ge⟩
  have hu₂_pos : 0 < u₂ := by
    rcases eq_or_lt_of_le hu₂_mem.1 with rfl | hpos
    · rw [hS₂_zero] at hu₂_eq
      exact absurd hu₂_eq hp_lt_one.ne'
    · exact hpos
  let t_2s : ℝ := u₂ ^ 2
  have ht2s_pos : 0 < t_2s := sq_pos_of_pos hu₂_pos
  have ht2s_eq : μp {p | t_2s ≤ p.1 ^ 2 / σ ^ 2} = μp {p | t ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2} := by
    rw [hS₂_eq_prob u₂ hu₂_mem.1, hu₂_eq, ← ENNReal.ofReal_toReal (measure_ne_top μp _)]
  exact ⟨t_2s, z_1s, ht2s_pos, ht2s_eq, hz1_eq⟩

private lemma gaussianReal_std_tail_eq_integral (x : ℝ) :
    gaussianReal 0 1 {z | x ≤ z} =
      ENNReal.ofReal ((√(2 * π))⁻¹ * ∫ u in Ioi x, Real.exp (-u ^ 2 / 2)) := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  change gaussianReal 0 (1 : ℝ≥0) (Ici x) = _
  rw [gaussianReal_apply_eq_integral 0 hv1 (Ici x)]
  congr 1
  have hpdf : gaussianPDFReal 0 1 = fun u => (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2) := by
    ext u
    rw [gaussianPDFReal_def]
    simp
  rw [hpdf, integral_const_mul, setIntegral_congr_set Ioi_ae_eq_Ici.symm]

private lemma tendsto_neg_half_sq_exp_atTop :
    Tendsto (fun u : ℝ => Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  refine ht.congr fun u => ?_
  dsimp
  rw [show -(1 / 2 : ℝ) * u ^ 2 = -u ^ 2 / 2 by ring]

private lemma gaussian_tail_inv_poly_bounds {x M : ℝ} (_hx : 0 < x)
    (P P' : ℝ → ℝ)
    (hderiv : ∀ u ∈ Ici x, HasDerivAt P (P' u) u)
    (hcontP' : ContinuousOn P' (Ioi x))
    (htendP : Tendsto P atTop (𝓝 0))
    (hbd : ∀ u ∈ Ioi x, |u * P u - P' u| ≤ M) :
    ((∀ u ∈ Ioi x, u * P u - P' u ≤ 1) →
      ENNReal.ofReal (P x * (Real.exp (-x ^ 2 / 2) / √(2 * π))) ≤
        gaussianReal 0 1 {z | x ≤ z}) ∧
    ((∀ u ∈ Ioi x, 1 ≤ u * P u - P' u) →
      gaussianReal 0 1 {z | x ≤ z} ≤
        ENNReal.ofReal (P x * (Real.exp (-x ^ 2 / 2) / √(2 * π)))) := by
  let F : ℝ → ℝ := fun u => -(P u * Real.exp (-u ^ 2 / 2))
  let F' : ℝ → ℝ := fun u => (u * P u - P' u) * Real.exp (-u ^ 2 / 2)
  have hderivF : ∀ u ∈ Ici x, HasDerivAt F (F' u) u := by
    intro u hu
    have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
        (Real.exp (-u ^ 2 / 2) * (-u)) u := by
      have harg : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-u) u := by
        convert ((hasDerivAt_pow 2 u).neg.div_const 2) using 1; ring
      exact harg.exp
    have hprod := (hderiv u hu).mul hd_exp
    convert hprod.neg using 1
    dsimp [F']
    ring
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (Ioi x) volume := by
    have h := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn (s := Ioi x)
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    congr 1; ring
  have hintF : IntegrableOn F' (Ioi x) volume := by
    have hcontP : ContinuousOn P (Ioi x) := fun u hu =>
      (hderiv u (le_of_lt hu.out)).continuousAt.continuousWithinAt
    have hcontF' : ContinuousOn F' (Ioi x) :=
      ((continuousOn_id.mul hcontP).sub hcontP').mul (Continuous.continuousOn (by fun_prop))
    have hbd' : ∀ u ∈ Ioi x, ‖F' u‖ ≤ M * Real.exp (-u ^ 2 / 2) := by
      intro u hu
      change |(u * P u - P' u) * Real.exp (-u ^ 2 / 2)| ≤ M * Real.exp (-u ^ 2 / 2)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hbd u hu) (Real.exp_pos _).le
    exact (hint_exp.const_mul M).mono' (hcontF'.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi hbd')
  have htendF : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (htendP.mul tendsto_neg_half_sq_exp_atTop).neg
  have hI : ∫ u in Ioi x, F' u = P x * Real.exp (-x ^ 2 / 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderivF hintF htendF, zero_sub]
    dsimp [F]; ring
  have hpi_nn : 0 ≤ (√(2 * π))⁻¹ := by positivity
  refine ⟨fun hle => ?_, fun hge => ?_⟩
  · have hmono : P x * Real.exp (-x ^ 2 / 2) ≤ ∫ u in Ioi x, Real.exp (-u ^ 2 / 2) := by
      rw [← hI]
      refine setIntegral_mono_on hintF hint_exp measurableSet_Ioi fun u hu => ?_
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hle u hu)
    rw [gaussianReal_std_tail_eq_integral]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hmono hpi_nn
    simpa only [div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using hmul
  · have hmono : ∫ u in Ioi x, Real.exp (-u ^ 2 / 2) ≤ P x * Real.exp (-x ^ 2 / 2) := by
      rw [← hI]
      refine setIntegral_mono_on hint_exp hintF measurableSet_Ioi fun u hu => ?_
      exact le_mul_of_one_le_left (Real.exp_pos _).le (hge u hu)
    rw [gaussianReal_std_tail_eq_integral]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hmono hpi_nn
    simpa only [div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using hmul

/-- Standard normal Mills-ratio tail bounds for every `x > 0`:
`(x / (x^2 + 1)) φ(x) ≤ Φ(-x) ≤ (1 / x) φ(x)`. -/
theorem gaussian_tail_mills_bounds {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal ((x / (x ^ 2 + 1)) * (Real.exp (-x ^ 2 / 2) / √(2 * π))) ≤
      gaussianReal 0 1 {z | x ≤ z} ∧
    gaussianReal 0 1 {z | x ≤ z} ≤
      ENNReal.ofReal ((1 / x) * (Real.exp (-x ^ 2 / 2) / √(2 * π))) := by
  refine ⟨?_, ?_⟩
  · let P : ℝ → ℝ := fun u => u / (u ^ 2 + 1)
    let P' : ℝ → ℝ := fun u => (1 - u ^ 2) / (u ^ 2 + 1) ^ 2
    have hderiv : ∀ u ∈ Ici x, HasDerivAt P (P' u) u := by
      intro u _
      have hd := (hasDerivAt_id u).div ((hasDerivAt_pow 2 u).add_const 1) (by positivity)
      convert hd using 1
      dsimp [P']; ring
    have hcontP' : ContinuousOn P' (Ioi x) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ => by positivity
    have htendP : Tendsto P atTop (𝓝 0) := by
      have hle : ∀ᶠ u : ℝ in atTop, ‖P u‖ ≤ u⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        change |u / (u ^ 2 + 1)| ≤ u⁻¹
        rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        nlinarith [inv_mul_cancel₀ hu.ne']
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hle (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    have hid : ∀ u : ℝ, u * P u - P' u = (u ^ 4 + 2 * u ^ 2 - 1) / (u ^ 2 + 1) ^ 2 := by
      intro u; dsimp [P, P']; field_simp; ring
    have hbd : ∀ u ∈ Ioi x, |u * P u - P' u| ≤ 1 := by
      intro u _
      rw [hid u, abs_div, abs_of_pos (by positivity : 0 < (u ^ 2 + 1) ^ 2),
          div_le_one (by positivity), abs_le]
      constructor <;> nlinarith [sq_nonneg u]
    have hle1 : ∀ u ∈ Ioi x, u * P u - P' u ≤ 1 := fun u hu => (abs_le.mp (hbd u hu)).2
    exact (gaussian_tail_inv_poly_bounds hx P P' hderiv hcontP' htendP hbd).1 hle1
  · let P : ℝ → ℝ := fun u => u⁻¹
    let P' : ℝ → ℝ := fun u => -(u ^ 2)⁻¹
    have hderiv : ∀ u ∈ Ici x, HasDerivAt P (P' u) u := fun u hu =>
      hasDerivAt_inv (hx.trans_le hu).ne'
    have hcontP' : ContinuousOn P' (Ioi x) :=
      (ContinuousOn.inv₀ (by fun_prop) fun u hu => pow_ne_zero 2 (hx.trans hu).ne').neg
    have htendP : Tendsto P atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hid : ∀ u : ℝ, u ≠ 0 → u * P u - P' u = 1 + u⁻¹ ^ 2 := by
      intro u hu; dsimp [P, P']; field_simp [hu]; ring
    have hbd : ∀ u ∈ Ioi x, |u * P u - P' u| ≤ 1 + x⁻¹ ^ 2 := by
      intro u hu
      have hu_pos : 0 < u := hx.trans hu
      rw [hid u hu_pos.ne', abs_of_pos (by positivity)]
      have h1 : u⁻¹ ≤ x⁻¹ := inv_anti₀ hx hu.le
      have h2 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
      gcongr
    have hge1 : ∀ u ∈ Ioi x, 1 ≤ u * P u - P' u := fun u hu => by
      rw [hid u (hx.trans hu).ne']; linarith [sq_nonneg u⁻¹]
    simpa [P] using (gaussian_tail_inv_poly_bounds hx P P' hderiv hcontP' htendP hbd).2 hge1

/-- Standard normal asymptotic-expansion tail bounds for every `x > 0`:
`(1/x - 1/x^3 + 3/x^5 - 15/x^7) φ(x) ≤ Φ(-x) ≤ (1/x - 1/x^3 + 3/x^5) φ(x)`. -/
theorem gaussian_tail_asymptotic_bounds {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal ((1 / x - 1 / x ^ 3 + 3 / x ^ 5 - 15 / x ^ 7) *
        (Real.exp (-x ^ 2 / 2) / √(2 * π))) ≤
      gaussianReal 0 1 {z | x ≤ z} ∧
    gaussianReal 0 1 {z | x ≤ z} ≤
      ENNReal.ofReal ((1 / x - 1 / x ^ 3 + 3 / x ^ 5) *
        (Real.exp (-x ^ 2 / 2) / √(2 * π))) := by
  refine ⟨?_, ?_⟩
  · let P : ℝ → ℝ := fun u => u⁻¹ - u⁻¹ ^ 3 + 3 * u⁻¹ ^ 5 - 15 * u⁻¹ ^ 7
    let P' : ℝ → ℝ := fun u => -(u⁻¹ ^ 2) + 3 * u⁻¹ ^ 4 - 15 * u⁻¹ ^ 6 + 105 * u⁻¹ ^ 8
    have hderiv : ∀ u ∈ Ici x, HasDerivAt P (P' u) u := by
      intro u hu
      have hu0 : u ≠ 0 := (hx.trans_le hu).ne'
      have h1 := hasDerivAt_inv hu0
      have h3 := h1.pow 3
      have h5 := (h1.pow 5).const_mul (3 : ℝ)
      have h7 := (h1.pow 7).const_mul (15 : ℝ)
      convert ((h1.sub h3).add h5).sub h7 using 1
      dsimp [P']
      field_simp [hu0]
      ring
    have hcontP' : ContinuousOn P' (Ioi x) := by
      intro u hu
      have hi : ContinuousAt (fun t : ℝ => t⁻¹) u := continuousAt_inv₀ (hx.trans hu).ne'
      exact (((((hi.pow 2).neg).add ((hi.pow 4).const_mul 3)).sub
        ((hi.pow 6).const_mul 15)).add ((hi.pow 8).const_mul 105)).continuousWithinAt
    have htendP : Tendsto P atTop (𝓝 0) := by
      have hi : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [P] using (((hi.sub (hi.pow 3)).add ((hi.pow 5).const_mul 3)).sub
        ((hi.pow 7).const_mul 15))
    have hid : ∀ u : ℝ, u ≠ 0 → u * P u - P' u = 1 - 105 * u⁻¹ ^ 8 := by
      intro u hu; dsimp [P, P']; field_simp [hu]; ring
    have hbd : ∀ u ∈ Ioi x, |u * P u - P' u| ≤ 1 + 105 * x⁻¹ ^ 8 := by
      intro u hu
      have hu_pos : 0 < u := hx.trans hu
      rw [hid u hu_pos.ne']
      have h1 : u⁻¹ ≤ x⁻¹ := inv_anti₀ hx hu.le
      have h2 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
      have hpow : u⁻¹ ^ 8 ≤ x⁻¹ ^ 8 := pow_le_pow_left₀ h2 h1 8
      calc |1 - 105 * u⁻¹ ^ 8| ≤ |1| + |105 * u⁻¹ ^ 8| := abs_sub _ _
        _ = 1 + 105 * u⁻¹ ^ 8 := by
            rw [abs_one, abs_of_nonneg (by positivity)]
        _ ≤ 1 + 105 * x⁻¹ ^ 8 := by linarith
    have hle1 : ∀ u ∈ Ioi x, u * P u - P' u ≤ 1 := fun u hu => by
      rw [hid u (hx.trans hu).ne']; linarith [pow_nonneg (inv_nonneg.mpr (hx.trans hu).le) 8]
    simpa [P, one_div, inv_pow] using
      (gaussian_tail_inv_poly_bounds hx P P' hderiv hcontP' htendP hbd).1 hle1
  · let P : ℝ → ℝ := fun u => u⁻¹ - u⁻¹ ^ 3 + 3 * u⁻¹ ^ 5
    let P' : ℝ → ℝ := fun u => -(u⁻¹ ^ 2) + 3 * u⁻¹ ^ 4 - 15 * u⁻¹ ^ 6
    have hderiv : ∀ u ∈ Ici x, HasDerivAt P (P' u) u := by
      intro u hu
      have hu0 : u ≠ 0 := (hx.trans_le hu).ne'
      have h1 := hasDerivAt_inv hu0
      have h3 := h1.pow 3
      have h5 := (h1.pow 5).const_mul (3 : ℝ)
      convert (h1.sub h3).add h5 using 1
      dsimp [P']
      field_simp [hu0]
      ring
    have hcontP' : ContinuousOn P' (Ioi x) := by
      intro u hu
      have hi : ContinuousAt (fun t : ℝ => t⁻¹) u := continuousAt_inv₀ (hx.trans hu).ne'
      exact ((((hi.pow 2).neg).add ((hi.pow 4).const_mul 3)).sub
        ((hi.pow 6).const_mul 15)).continuousWithinAt
    have htendP : Tendsto P atTop (𝓝 0) := by
      have hi : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [P] using ((hi.sub (hi.pow 3)).add ((hi.pow 5).const_mul 3))
    have hid : ∀ u : ℝ, u ≠ 0 → u * P u - P' u = 1 + 15 * u⁻¹ ^ 6 := by
      intro u hu; dsimp [P, P']; field_simp [hu]; ring
    have hbd : ∀ u ∈ Ioi x, |u * P u - P' u| ≤ 1 + 15 * x⁻¹ ^ 6 := by
      intro u hu
      have hu_pos : 0 < u := hx.trans hu
      rw [hid u hu_pos.ne', abs_of_pos (by positivity)]
      have h1 : u⁻¹ ≤ x⁻¹ := inv_anti₀ hx hu.le
      have h2 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu_pos.le
      have hpow : u⁻¹ ^ 6 ≤ x⁻¹ ^ 6 := pow_le_pow_left₀ h2 h1 6
      linarith
    have hge1 : ∀ u ∈ Ioi x, 1 ≤ u * P u - P' u := fun u hu => by
      rw [hid u (hx.trans hu).ne']; linarith [pow_nonneg (inv_nonneg.mpr (hx.trans hu).le) 6]
    simpa [P, one_div, inv_pow] using
      (gaussian_tail_inv_poly_bounds hx P P' hderiv hcontP' htendP hbd).2 hge1

private def expPoly10 (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 +
    y ^ 6 / 720 + y ^ 7 / 5040 + y ^ 8 / 40320 + y ^ 9 / 362880

private lemma expPoly10_eq_sum (y : ℝ) :
    expPoly10 y = ∑ m ∈ Finset.range 10, y ^ m / m.factorial := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  dsimp [expPoly10]
  norm_num

private lemma exp_rat_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq8 : q ≤ 8) :
    expPoly10 (q / 8) ^ 8 ≤ Real.exp q ∧
    Real.exp q ≤ (expPoly10 (q / 8) + (q / 8) ^ 10 * 11 / 36288000) ^ 8 := by
  have hy0 : 0 ≤ q / 8 := by linarith
  have hy1 : q / 8 ≤ 1 := by linarith
  have hlo : expPoly10 (q / 8) ≤ Real.exp (q / 8) := by
    rw [expPoly10_eq_sum]
    exact Real.sum_le_exp_of_nonneg hy0 10
  have hhi : Real.exp (q / 8) ≤ expPoly10 (q / 8) + (q / 8) ^ 10 * 11 / 36288000 := by
    rw [expPoly10_eq_sum]
    have hb := Real.exp_bound' hy0 hy1 (n := 10) (by norm_num)
    convert hb using 2
    norm_num [Nat.factorial]
  have hpoly_nn : 0 ≤ expPoly10 (q / 8) := by
    rw [expPoly10_eq_sum]
    exact Finset.sum_nonneg fun m _ => div_nonneg (pow_nonneg hy0 m) (Nat.cast_nonneg _)
  have hexp8 : Real.exp q = Real.exp (q / 8) ^ 8 := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp8]
  exact ⟨pow_le_pow_left₀ hpoly_nn hlo 8, pow_le_pow_left₀ (Real.exp_pos _).le hhi 8⟩

private lemma exp_upper_of_poly10 {q p_hi : ℝ} (hq0 : 0 ≤ q) (hq8 : q ≤ 8)
    (hp : expPoly10 (q / 8) + (q / 8) ^ 10 * 11 / 36288000 ≤ p_hi) :
    Real.exp q ≤ p_hi ^ 8 := by
  have hpoly_nn : 0 ≤ expPoly10 (q / 8) := by
    rw [expPoly10_eq_sum]
    exact Finset.sum_nonneg fun m _ =>
      div_nonneg (pow_nonneg (by linarith) m) (Nat.cast_nonneg _)
  have hterm_nn : 0 ≤ (q / 8) ^ 10 * 11 / 36288000 := by positivity
  exact (exp_rat_bounds hq0 hq8).2.trans (pow_le_pow_left₀ (by linarith) hp 8)

private lemma exp_lower_of_poly10 {q p_lo : ℝ} (hq0 : 0 ≤ q) (hq8 : q ≤ 8)
    (hp_nn : 0 ≤ p_lo) (hp : p_lo ≤ expPoly10 (q / 8)) :
    p_lo ^ 8 ≤ Real.exp q :=
  (pow_le_pow_left₀ hp_nn hp 8).trans (exp_rat_bounds hq0 hq8).1

private lemma gaussianReal_sigma_sq_one_sided_eq {σ a : ℝ} (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    gaussianReal 0 v {z | a * σ ≤ z} = gaussianReal 0 1 {z | a ≤ z} := by
  intro v
  have hmap : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 v := by
    simpa [v] using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) σ
  change gaussianReal 0 v (Ici (a * σ)) = gaussianReal 0 1 (Ici a)
  rw [← hmap, Measure.map_apply (measurable_id'.const_mul σ) measurableSet_Ici]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_Ici]
  rw [mul_comm σ y, mul_le_mul_iff_left₀ hσ]

private lemma gaussianReal_sigma_sq_two_sided_eq {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    (gaussianReal 0 v).prod (gaussianReal 0 v) {p | a ^ 2 ≤ p.1 ^ 2 / σ ^ 2} =
      ENNReal.ofReal 2 * gaussianReal 0 1 {z | a ≤ z} := by
  intro v
  let μ := gaussianReal 0 v
  have hprod : μ.prod μ {p | a ^ 2 ≤ p.1 ^ 2 / σ ^ 2} = μ {x | a ^ 2 ≤ x ^ 2 / σ ^ 2} := by
    have hset : {p : ℝ × ℝ | a ^ 2 ≤ p.1 ^ 2 / σ ^ 2} = {x : ℝ | a ^ 2 ≤ x ^ 2 / σ ^ 2} ×ˢ Set.univ := by
      ext p; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
  rw [hprod]
  have hset : {x : ℝ | a ^ 2 ≤ x ^ 2 / σ ^ 2} = Ici (a * σ) ∪ Iic (-(a * σ)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic]
    rw [le_div_iff₀ (sq_pos_of_pos hσ), ← mul_pow, sq_le_sq, abs_of_nonneg (mul_pos ha hσ).le]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      exact ⟨fun h => Or.inl h, fun h => h.elim id fun h2 => by linarith [mul_pos ha hσ]⟩
    · rw [abs_of_neg (not_le.mp hx)]
      exact ⟨fun h => Or.inr (by linarith), fun h => h.elim (fun h1 => by linarith [mul_pos ha hσ]) (fun h2 => by linarith)⟩
  have hdisj : Disjoint (Ici (a * σ)) (Iic (-(a * σ))) := Set.disjoint_left.mpr fun x h1 h2 => by
    rw [Set.mem_Ici] at h1; rw [Set.mem_Iic] at h2; linarith [mul_pos ha hσ]
  rw [hset, measure_union hdisj measurableSet_Iic]
  have hpos_eq : μ (Ici (a * σ)) = gaussianReal 0 1 {z | a ≤ z} :=
    gaussianReal_sigma_sq_one_sided_eq hσ
  have hneg_eq : μ (Iic (-(a * σ))) = gaussianReal 0 1 {z | a ≤ z} := by
    have hmap : (gaussianReal 0 1).map (σ * ·) = μ := by
      simpa [μ, v] using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) σ
    have h1 : μ (Iic (-(a * σ))) = gaussianReal 0 1 (Iic (-a)) := by
      rw [← hmap, Measure.map_apply (measurable_id'.const_mul σ) measurableSet_Iic]
      congr 1; ext y; simp only [Set.mem_preimage, Set.mem_Iic]
      rw [show -(a * σ) = σ * (-a) by ring, mul_le_mul_iff_right₀ hσ]
    have h2 : gaussianReal 0 1 (Iic (-a)) = gaussianReal 0 1 (Ici a) := by
      have hneg := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      rw [neg_zero] at hneg
      conv_lhs => rw [← hneg, Measure.map_apply measurable_neg measurableSet_Iic]
      congr 1; ext y; simp
    rw [h1, h2]; rfl
  rw [hpos_eq, hneg_eq, ← two_mul]
  congr 1
  norm_num

private lemma chi2_two_sided_match_to_std {σ x2 t_2s : ℝ}
    (hσ : 0 < σ) (hx2 : 0 < x2)
    (hmatch : (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
        {p | t_2s ≤ p.1 ^ 2 / σ ^ 2} =
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
        {p | x2 ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}) :
    ENNReal.ofReal 2 * gaussianReal 0 1 {z | Real.sqrt t_2s ≤ z} =
      ENNReal.ofReal (Real.exp (-x2 / 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (sq_pos_of_pos hσ).ne'
  have ht2s : 0 < t_2s := chi2_two_sided_threshold_pos v hv hσ hx2 hmatch
  have hz_pos : 0 < Real.sqrt t_2s := Real.sqrt_pos.mpr ht2s
  have h1 : (gaussianReal 0 v).prod (gaussianReal 0 v) {p | t_2s ≤ p.1 ^ 2 / σ ^ 2} =
      ENNReal.ofReal 2 * gaussianReal 0 1 {z | Real.sqrt t_2s ≤ z} := by
    have hset : {p : ℝ × ℝ | t_2s ≤ p.1 ^ 2 / σ ^ 2} =
        {p : ℝ × ℝ | (Real.sqrt t_2s) ^ 2 ≤ p.1 ^ 2 / σ ^ 2} := by
      ext p; simp only [Set.mem_setOf_eq, Real.sq_sqrt ht2s.le]
    rw [hset]
    exact gaussianReal_sigma_sq_two_sided_eq hσ hz_pos
  rw [← h1]
  exact hmatch.trans (chi2_two_survival_sigma_sq_eq hσ hx2.le)

private lemma chi2_one_sided_match_to_std {σ x2 z_1s : ℝ}
    (hσ : 0 < σ) (hx2 : 0 ≤ x2)
    (hmatch : gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ {z | z_1s * σ ≤ z} =
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).prod (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
        {p | x2 ≤ (p.1 ^ 2 + p.2 ^ 2) / σ ^ 2}) :
    ENNReal.ofReal 1 * gaussianReal 0 1 {z | z_1s ≤ z} =
      ENNReal.ofReal (Real.exp (-x2 / 2)) := by
  have h1 := (gaussianReal_sigma_sq_one_sided_eq (a := z_1s) hσ).symm.trans hmatch
  have h2 := h1.trans (chi2_two_survival_sigma_sq_eq hσ hx2)
  simpa using h2

private lemma z_twoway_half_div_eq_sqrt {W₁ N₁ W₂ N₂ σ : ℝ}
    (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hσ : 0 < σ) :
    Z_twoway W₁ N₁ W₂ N₂ (1 / 2) / σ = Real.sqrt ((W₁ ^ 2 / N₁ + W₂ ^ 2 / N₂) / σ ^ 2) := by
  have htw := Z_twoway_both_nonneg hW₁ hW₂ hN₁ hN₂ (by norm_num : (1 / 2 : ℝ) < 1)
  have hg : gamma (1 / 2 : ℝ) = 2 := by unfold gamma; norm_num
  have hz1 : Z_alpha W₁ N₁ (1 / 2) ^ (2 : ℝ) = W₁ ^ 2 / N₁ := by
    unfold Z_alpha
    rw [Real.div_rpow hW₁ (Real.rpow_nonneg hN₁.le _), ← Real.rpow_mul hN₁.le,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  have hz2 : Z_alpha W₂ N₂ (1 / 2) ^ (2 : ℝ) = W₂ ^ 2 / N₂ := by
    unfold Z_alpha
    rw [Real.div_rpow hW₂ (Real.rpow_nonneg hN₂.le _), ← Real.rpow_mul hN₂.le,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  rw [htw, hg, hz1, hz2, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_div (add_nonneg (div_nonneg (sq_nonneg _) hN₁.le) (div_nonneg (sq_nonneg _) hN₂.le))]
  rw [Real.sqrt_sq hσ.le]

private lemma chi2_shrinkage_of_mills_bounds
    {x2 s_lo s_hi mult zl zu zl2 zu2 p_hi p_lo : ℝ}
    (hx2 : 0 < x2) (_hs0 : 0 ≤ s_lo) (_hs_lt : s_lo < s_hi) (hs1 : s_hi < 1)
    (hm_pos : 0 < mult)
    (hzl_pos : 0 < zl) (hzu_pos : 0 < zu)
    (hzl : zl ^ 2 < (1 - s_lo) ^ 2 * x2) (hzu : (1 - s_lo) ^ 2 * x2 < zu ^ 2)
    (hzl2_pos : 0 < zl2) (hzu2_pos : 0 < zu2)
    (hzl2 : zl2 ^ 2 < (1 - s_hi) ^ 2 * x2) (hzu2 : (1 - s_hi) ^ 2 * x2 < zu2 ^ 2)
    (hexp_hi : Real.exp (x2 * (1 - (1 - s_lo) ^ 2) / 2) ≤ p_hi ^ 8)
    (hp_lo_nn : 0 ≤ p_lo)
    (hexp_lo : p_lo ^ 8 ≤ Real.exp (x2 * (1 - (1 - s_hi) ^ 2) / 2))
    (hpoly_lo_nn : 0 ≤ 1 / zu2 - 1 / zl2 ^ 3 + 3 / zu2 ^ 5 - 15 / zl2 ^ 7)
    (hcert_lo :
      (mult * (1 / zl - 1 / zu ^ 3 + 3 / zl ^ 5) * p_hi ^ 8) ^ 2 < 2 * (3141592 / 1000000 : ℝ))
    (hcert_hi :
      2 * (3141593 / 1000000 : ℝ) <
        (mult * (1 / zu2 - 1 / zl2 ^ 3 + 3 / zu2 ^ 5 - 15 / zl2 ^ 7) * p_lo ^ 8) ^ 2)
    {z_star : ℝ}
    (hmatch : ENNReal.ofReal mult * gaussianReal 0 1 {z | z_star ≤ z} =
      ENNReal.ofReal (Real.exp (-x2 / 2))) :
    s_lo < 1 - z_star / Real.sqrt x2 ∧ 1 - z_star / Real.sqrt x2 < s_hi := by
  let x : ℝ := Real.sqrt x2
  have hx : 0 < x := Real.sqrt_pos.mpr hx2
  have h1lo : 0 < 1 - s_lo := by linarith
  have h1hi : 0 < 1 - s_hi := by linarith
  let z_hi : ℝ := (1 - s_lo) * x
  let z_lo : ℝ := (1 - s_hi) * x
  have hz_hi_pos : 0 < z_hi := mul_pos h1lo hx
  have hz_lo_pos : 0 < z_lo := mul_pos h1hi hx
  have hzhi_sq : z_hi ^ 2 = (1 - s_lo) ^ 2 * x2 := by
    dsimp [z_hi, x]; rw [mul_pow, Real.sq_sqrt hx2.le]
  have hzlo_sq : z_lo ^ 2 = (1 - s_hi) ^ 2 * x2 := by
    dsimp [z_lo, x]; rw [mul_pow, Real.sq_sqrt hx2.le]
  have hzhi_gt : zl < z_hi := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg zl) (hzl.trans_eq hzhi_sq.symm)
    rwa [Real.sqrt_sq hzl_pos.le, Real.sqrt_sq hz_hi_pos.le] at h
  have hzhi_lt : z_hi < zu := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg z_hi) (hzhi_sq.symm ▸ hzu)
    rwa [Real.sqrt_sq hz_hi_pos.le, Real.sqrt_sq hzu_pos.le] at h
  have hzlo_gt : zl2 < z_lo := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg zl2) (hzl2.trans_eq hzlo_sq.symm)
    rwa [Real.sqrt_sq hzl2_pos.le, Real.sqrt_sq hz_lo_pos.le] at h
  have hzlo_lt : z_lo < zu2 := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg z_lo) (hzlo_sq.symm ▸ hzu2)
    rwa [Real.sqrt_sq hz_lo_pos.le, Real.sqrt_sq hzu2_pos.le] at h
  have hstar_lt : z_star < z_hi := by
    let q := x2 * (1 - (1 - s_lo) ^ 2) / 2
    have hpoly_hi : 1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5 ≤ 1 / zl - 1 / zu ^ 3 + 3 / zl ^ 5 := by
      have h1 : 1 / z_hi < 1 / zl := one_div_lt_one_div_of_lt hzl_pos hzhi_gt
      have h3 : 1 / zu ^ 3 < 1 / z_hi ^ 3 := one_div_lt_one_div_of_lt (pow_pos hz_hi_pos 3)
        (pow_lt_pow_left₀ hzhi_lt hz_hi_pos.le (by omega))
      have h5 : 3 / z_hi ^ 5 < 3 / zl ^ 5 := div_lt_div_of_pos_left (by norm_num) (pow_pos hzl_pos 5)
        (pow_lt_pow_left₀ hzhi_gt hzl_pos.le (by omega))
      linarith
    have hpoly_hi_nn : 0 ≤ 1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5 := by
      rw [show 1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5 =
          ((z_hi ^ 2 - 1 / 2) ^ 2 + 11 / 4) / z_hi ^ 5 by field_simp [hz_hi_pos.ne']; ring]
      positivity
    have hsqrt_pi : 2 * (3141592 / 1000000 : ℝ) < 2 * π := by linarith [Real.pi_gt_d6]
    have hprod_lt : mult * (1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5) * Real.exp q < √(2 * π) := by
      have hle1 : mult * (1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5) * Real.exp q ≤
          mult * (1 / zl - 1 / zu ^ 3 + 3 / zl ^ 5) * p_hi ^ 8 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly_hi hm_pos.le) hexp_hi (Real.exp_pos q).le
          (mul_nonneg hm_pos.le (hpoly_hi_nn.trans hpoly_hi))
      have hsq_lt : (mult * (1 / zl - 1 / zu ^ 3 + 3 / zl ^ 5) * p_hi ^ 8) ^ 2 < 2 * π :=
        hcert_lo.trans hsqrt_pi
      have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      have hp_hi_pos : 0 < p_hi ^ 8 := lt_of_lt_of_le (Real.exp_pos q) hexp_hi
      rw [Real.sqrt_sq (mul_nonneg (mul_nonneg hm_pos.le (hpoly_hi_nn.trans hpoly_hi)) hp_hi_pos.le)] at hrt
      exact hle1.trans_lt hrt
    have hexp_eq : Real.exp (-z_hi ^ 2 / 2) = Real.exp (-x2 / 2) * Real.exp q := by
      rw [← Real.exp_add]
      congr 1
      dsimp [q]
      rw [hzhi_sq]
      ring
    have htail_hi := (gaussian_tail_asymptotic_bounds hz_hi_pos).2
    have hmul_tail : ENNReal.ofReal mult * gaussianReal 0 1 {z | z_hi ≤ z} ≤
        ENNReal.ofReal (mult * ((1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5) *
          (Real.exp (-z_hi ^ 2 / 2) / √(2 * π)))) := by
      have hle := mul_le_mul_right htail_hi (ENNReal.ofReal mult)
      rwa [← ENNReal.ofReal_mul hm_pos.le] at hle
    have hnum_lt :
        mult * ((1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5) * (Real.exp (-z_hi ^ 2 / 2) / √(2 * π))) <
          Real.exp (-x2 / 2) := by
      rw [hexp_eq]
      have hre :
          mult * ((1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5) *
            ((Real.exp (-x2 / 2) * Real.exp q) / √(2 * π))) =
          Real.exp (-x2 / 2) * ((mult * (1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5) * Real.exp q) / √(2 * π)) := by
        ring
      rw [hre]
      have hlt1 : (mult * (1 / z_hi - 1 / z_hi ^ 3 + 3 / z_hi ^ 5) * Real.exp q) / √(2 * π) < 1 :=
        (div_lt_one (by positivity : 0 < √(2 * π))).mpr hprod_lt
      exact mul_lt_of_lt_one_right (Real.exp_pos (-x2 / 2)) hlt1
    have hstrict_enn : ENNReal.ofReal mult * gaussianReal 0 1 {z | z_hi ≤ z} <
        ENNReal.ofReal (Real.exp (-x2 / 2)) := by
      refine hmul_tail.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hnum_lt)
    rw [← hmatch] at hstrict_enn
    by_contra hge
    have hmono : gaussianReal 0 1 {z | z_star ≤ z} ≤ gaussianReal 0 1 {z | z_hi ≤ z} :=
      measure_mono fun z hz => (not_lt.mp hge).trans hz
    exact hstrict_enn.not_ge (mul_le_mul_right hmono (ENNReal.ofReal mult))
  have hstar_gt : z_lo < z_star := by
    let q := x2 * (1 - (1 - s_hi) ^ 2) / 2
    have hpoly_lo :
        1 / zu2 - 1 / zl2 ^ 3 + 3 / zu2 ^ 5 - 15 / zl2 ^ 7 ≤
          1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7 := by
      have h1 : 1 / zu2 < 1 / z_lo := one_div_lt_one_div_of_lt hz_lo_pos hzlo_lt
      have h3 : 1 / z_lo ^ 3 < 1 / zl2 ^ 3 := one_div_lt_one_div_of_lt (pow_pos hzl2_pos 3)
        (pow_lt_pow_left₀ hzlo_gt hzl2_pos.le (by omega))
      have h5 : 3 / zu2 ^ 5 < 3 / z_lo ^ 5 := div_lt_div_of_pos_left (by norm_num) (pow_pos hz_lo_pos 5)
        (pow_lt_pow_left₀ hzlo_lt hz_lo_pos.le (by omega))
      have h7 : 15 / z_lo ^ 7 < 15 / zl2 ^ 7 := div_lt_div_of_pos_left (by norm_num) (pow_pos hzl2_pos 7)
        (pow_lt_pow_left₀ hzlo_gt hzl2_pos.le (by omega))
      linarith
    have hsqrt_pi : 2 * π < 2 * (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
    have hprod_gt : √(2 * π) < mult * (1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7) * Real.exp q := by
      have hsq_gt : 2 * π < (mult * (1 / zu2 - 1 / zl2 ^ 3 + 3 / zu2 ^ 5 - 15 / zl2 ^ 7) * p_lo ^ 8) ^ 2 :=
        hsqrt_pi.trans hcert_hi
      have hrt := Real.sqrt_lt_sqrt (by positivity) hsq_gt
      rw [Real.sqrt_sq (mul_nonneg (mul_nonneg hm_pos.le hpoly_lo_nn) (pow_nonneg hp_lo_nn 8))] at hrt
      have hle2 : mult * (1 / zu2 - 1 / zl2 ^ 3 + 3 / zu2 ^ 5 - 15 / zl2 ^ 7) * p_lo ^ 8 ≤
          mult * (1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7) * Real.exp q :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly_lo hm_pos.le) hexp_lo (pow_nonneg hp_lo_nn 8)
          (mul_nonneg hm_pos.le (hpoly_lo_nn.trans hpoly_lo))
      exact hrt.trans_le hle2
    have hexp_eq : Real.exp (-z_lo ^ 2 / 2) = Real.exp (-x2 / 2) * Real.exp q := by
      rw [← Real.exp_add]
      congr 1
      dsimp [q]
      rw [hzlo_sq]
      ring
    have htail_lo := (gaussian_tail_asymptotic_bounds hz_lo_pos).1
    have hmul_tail :
        ENNReal.ofReal (mult * ((1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7) *
          (Real.exp (-z_lo ^ 2 / 2) / √(2 * π)))) ≤
        ENNReal.ofReal mult * gaussianReal 0 1 {z | z_lo ≤ z} := by
      have hle := mul_le_mul_right htail_lo (ENNReal.ofReal mult)
      rwa [← ENNReal.ofReal_mul hm_pos.le] at hle
    have hnum_gt :
        Real.exp (-x2 / 2) <
          mult * ((1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7) *
            (Real.exp (-z_lo ^ 2 / 2) / √(2 * π))) := by
      rw [hexp_eq]
      have hre :
          mult * ((1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7) *
            ((Real.exp (-x2 / 2) * Real.exp q) / √(2 * π))) =
          Real.exp (-x2 / 2) * ((mult * (1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7) * Real.exp q) / √(2 * π)) := by
        ring
      rw [hre]
      have hgt1 : 1 < (mult * (1 / z_lo - 1 / z_lo ^ 3 + 3 / z_lo ^ 5 - 15 / z_lo ^ 7) * Real.exp q) / √(2 * π) :=
        (one_lt_div (by positivity : 0 < √(2 * π))).mpr hprod_gt
      exact lt_mul_of_one_lt_right (Real.exp_pos (-x2 / 2)) hgt1
    have hstrict_enn : ENNReal.ofReal (Real.exp (-x2 / 2)) <
        ENNReal.ofReal mult * gaussianReal 0 1 {z | z_lo ≤ z} := by
      refine ((ENNReal.ofReal_lt_ofReal_iff ((Real.exp_pos (-x2 / 2)).trans hnum_gt)).mpr hnum_gt).trans_le hmul_tail
    rw [← hmatch] at hstrict_enn
    by_contra hle
    have hmono : gaussianReal 0 1 {z | z_lo ≤ z} ≤ gaussianReal 0 1 {z | z_star ≤ z} :=
      measure_mono fun z hz => (not_lt.mp hle).trans hz
    exact hstrict_enn.not_ge (mul_le_mul_right hmono (ENNReal.ofReal mult))
  refine ⟨?_, ?_⟩
  · dsimp [z_hi] at hstar_lt
    have h1 : z_star / x < 1 - s_lo := (div_lt_iff₀ hx).mpr hstar_lt
    linarith
  · dsimp [z_lo] at hstar_gt
    have h1 : 1 - s_hi < z_star / x := (lt_div_iff₀ hx).mpr hstar_gt
    linarith

private lemma chi2_rat_shrinkage_step
    (x2_num x2_den s_lo s_hi mult zl zu zl2 zu2 p_hi p_lo : ℝ)
    {z_star : ℝ}
    (hmatch : ENNReal.ofReal mult * gaussianReal 0 1 {z | z_star ≤ z} =
      ENNReal.ofReal (Real.exp (-(x2_num / x2_den) / 2)))
    (hx2_den : 0 < x2_den := by norm_num) (hx2_num : 0 < x2_num := by norm_num)
    (hs0 : 0 ≤ s_lo := by norm_num) (hs_lt : s_lo < s_hi := by norm_num)
    (hs1 : s_hi < 1 := by norm_num) (hm_pos : 0 < mult := by norm_num)
    (hzl_pos : 0 < zl := by norm_num) (hzu_pos : 0 < zu := by norm_num)
    (hzl : zl ^ 2 * x2_den < (1 - s_lo) ^ 2 * x2_num := by norm_num)
    (hzu : (1 - s_lo) ^ 2 * x2_num < zu ^ 2 * x2_den := by norm_num)
    (hzl2_pos : 0 < zl2 := by norm_num) (hzu2_pos : 0 < zu2 := by norm_num)
    (hzl2 : zl2 ^ 2 * x2_den < (1 - s_hi) ^ 2 * x2_num := by norm_num)
    (hzu2 : (1 - s_hi) ^ 2 * x2_num < zu2 ^ 2 * x2_den := by norm_num)
    (hq0 : 0 ≤ (x2_num / x2_den) * (1 - (1 - s_lo) ^ 2) / 2 := by norm_num)
    (hq0_8 : (x2_num / x2_den) * (1 - (1 - s_lo) ^ 2) / 2 ≤ 8 := by norm_num)
    (hq1 : 0 ≤ (x2_num / x2_den) * (1 - (1 - s_hi) ^ 2) / 2 := by norm_num)
    (hq1_8 : (x2_num / x2_den) * (1 - (1 - s_hi) ^ 2) / 2 ≤ 8 := by norm_num)
    (hp_hi : expPoly10 (((x2_num / x2_den) * (1 - (1 - s_lo) ^ 2) / 2) / 8) +
        (((x2_num / x2_den) * (1 - (1 - s_lo) ^ 2) / 2) / 8) ^ 10 * 11 / 36288000 ≤ p_hi := by
        norm_num [expPoly10])
    (hp_lo_nn : 0 ≤ p_lo := by norm_num)
    (hp_lo : p_lo ≤ expPoly10 (((x2_num / x2_den) * (1 - (1 - s_hi) ^ 2) / 2) / 8) := by
        norm_num [expPoly10])
    (hpoly_lo_nn : 0 ≤ 1 / zu2 - 1 / zl2 ^ 3 + 3 / zu2 ^ 5 - 15 / zl2 ^ 7 := by norm_num)
    (hcert_lo :
      (mult * (1 / zl - 1 / zu ^ 3 + 3 / zl ^ 5) * p_hi ^ 8) ^ 2 < 2 * (3141592 / 1000000 : ℝ) := by
        norm_num)
    (hcert_hi :
      2 * (3141593 / 1000000 : ℝ) <
        (mult * (1 / zu2 - 1 / zl2 ^ 3 + 3 / zu2 ^ 5 - 15 / zl2 ^ 7) * p_lo ^ 8) ^ 2 := by
        norm_num) :
    s_lo < 1 - z_star / Real.sqrt (x2_num / x2_den) ∧
      1 - z_star / Real.sqrt (x2_num / x2_den) < s_hi :=
  chi2_shrinkage_of_mills_bounds (div_pos hx2_num hx2_den) hs0 hs_lt hs1 hm_pos
    hzl_pos hzu_pos
    (by rw [← mul_div_assoc]; exact (lt_div_iff₀ hx2_den).mpr hzl)
    (by rw [← mul_div_assoc]; exact (div_lt_iff₀ hx2_den).mpr hzu)
    hzl2_pos hzu2_pos
    (by rw [← mul_div_assoc]; exact (lt_div_iff₀ hx2_den).mpr hzl2)
    (by rw [← mul_div_assoc]; exact (div_lt_iff₀ hx2_den).mpr hzu2)
    (exp_upper_of_poly10 hq0 hq0_8 hp_hi) hp_lo_nn (exp_lower_of_poly10 hq1 hq1_8 hp_lo_nn hp_lo)
    hpoly_lo_nn hcert_lo hcert_hi hmatch

/-- Appendix B (`app:twoway`, Null calibration): for `σ = 0.065` and the two-way career records of
Ruth `(162.3, 10628, 20.4, 4896)`, Ohtani `(38.4, 4947, 19.4, 2479)`, Rogan
`(20.5, 2326, 37.3, 6063)`, and Dihigo `(12.4, 1673, 10.0, 1702)`, matching the `χ²_2` tail
survival probability `P((Z₁² + Z₂²)/σ² ≥ (Z_{1/2,2D}/σ)²)` to two-sided `χ²_1` (`P(Z₁²/σ² ≥ t_2s)`)
and one-sided normal (`P(Z₁ ≥ z_1s σ)`) shrinks `Z_{1/2,2D}` by `0.6%` (Ruth), `2.4%` (Ohtani),
`2.6%` (Rogan), `5.7%` (Dihigo) two-sided, and `0.7%`, `3.1%`, `3.3%`, `7.7%` one-sided.
(Existence of all matched pairs `(t_2s, z_1s)` is guaranteed by `chi2_calibration_exists`.) -/
theorem paper_chi2_calibration_examples
    {tr2 zr1 to2 zo1 tro2 zro1 td2 zd1 : ℝ}
    (htr2 :
      (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | tr2 ≤ p.1 ^ 2 / (65 / 1000 : ℝ) ^ 2} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (hzr1 :
      gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩ {z | zr1 * (65 / 1000) ≤ z} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (hto2 :
      (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | to2 ≤ p.1 ^ 2 / (65 / 1000 : ℝ) ^ 2} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (hzo1 :
      gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩ {z | zo1 * (65 / 1000) ≤ z} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (htro2 :
      (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | tro2 ≤ p.1 ^ 2 / (65 / 1000 : ℝ) ^ 2} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (205 / 10) 2326 (373 / 10) 6063 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (hzro1 :
      gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩ {z | zro1 * (65 / 1000) ≤ z} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (205 / 10) 2326 (373 / 10) 6063 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (htd2 :
      (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | td2 ≤ p.1 ^ 2 / (65 / 1000 : ℝ) ^ 2} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (124 / 10) 1673 10 1702 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (hzd1 :
      gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩ {z | zd1 * (65 / 1000) ≤ z} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (124 / 10) 1673 10 1702 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2}) :
    ((0.0055 : ℝ) < 1 - Real.sqrt tr2 / (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) / (65 / 1000)) ∧
     1 - Real.sqrt tr2 / (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) / (65 / 1000)) < (0.0065 : ℝ)) ∧
    ((0.0065 : ℝ) < 1 - zr1 / (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) / (65 / 1000)) ∧
     1 - zr1 / (Z_twoway (1623 / 10) 10628 (204 / 10) 4896 (1 / 2) / (65 / 1000)) < (0.0075 : ℝ)) ∧
    ((0.0235 : ℝ) < 1 - Real.sqrt to2 / (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 2) / (65 / 1000)) ∧
     1 - Real.sqrt to2 / (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 2) / (65 / 1000)) < (0.0245 : ℝ)) ∧
    ((0.0305 : ℝ) < 1 - zo1 / (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 2) / (65 / 1000)) ∧
     1 - zo1 / (Z_twoway (384 / 10) 4947 (194 / 10) 2479 (1 / 2) / (65 / 1000)) < (0.0315 : ℝ)) ∧
    ((0.0255 : ℝ) < 1 - Real.sqrt tro2 / (Z_twoway (205 / 10) 2326 (373 / 10) 6063 (1 / 2) / (65 / 1000)) ∧
     1 - Real.sqrt tro2 / (Z_twoway (205 / 10) 2326 (373 / 10) 6063 (1 / 2) / (65 / 1000)) < (0.0265 : ℝ)) ∧
    ((0.0325 : ℝ) < 1 - zro1 / (Z_twoway (205 / 10) 2326 (373 / 10) 6063 (1 / 2) / (65 / 1000)) ∧
     1 - zro1 / (Z_twoway (205 / 10) 2326 (373 / 10) 6063 (1 / 2) / (65 / 1000)) < (0.0335 : ℝ)) ∧
    ((0.0565 : ℝ) < 1 - Real.sqrt td2 / (Z_twoway (124 / 10) 1673 10 1702 (1 / 2) / (65 / 1000)) ∧
     1 - Real.sqrt td2 / (Z_twoway (124 / 10) 1673 10 1702 (1 / 2) / (65 / 1000)) < (0.0575 : ℝ)) ∧
    ((0.0765 : ℝ) < 1 - zd1 / (Z_twoway (124 / 10) 1673 10 1702 (1 / 2) / (65 / 1000)) ∧
     1 - zd1 / (Z_twoway (124 / 10) 1673 10 1702 (1 / 2) / (65 / 1000)) < (0.0775 : ℝ)) := by
  have hzr_eq := z_twoway_half_div_eq_sqrt
    (by norm_num : (0 : ℝ) ≤ 1623 / 10) (by norm_num : (0 : ℝ) ≤ 204 / 10)
    (by norm_num : (0 : ℝ) < 10628) (by norm_num : (0 : ℝ) < 4896) (by norm_num : (0 : ℝ) < 65 / 1000)
  have hzo_eq := z_twoway_half_div_eq_sqrt
    (by norm_num : (0 : ℝ) ≤ 384 / 10) (by norm_num : (0 : ℝ) ≤ 194 / 10)
    (by norm_num : (0 : ℝ) < 4947) (by norm_num : (0 : ℝ) < 2479) (by norm_num : (0 : ℝ) < 65 / 1000)
  have hzro_eq := z_twoway_half_div_eq_sqrt
    (by norm_num : (0 : ℝ) ≤ 205 / 10) (by norm_num : (0 : ℝ) ≤ 373 / 10)
    (by norm_num : (0 : ℝ) < 2326) (by norm_num : (0 : ℝ) < 6063) (by norm_num : (0 : ℝ) < 65 / 1000)
  have hzd_eq := z_twoway_half_div_eq_sqrt
    (by norm_num : (0 : ℝ) ≤ 124 / 10) (by norm_num : (0 : ℝ) ≤ 10)
    (by norm_num : (0 : ℝ) < 1673) (by norm_num : (0 : ℝ) < 1702) (by norm_num : (0 : ℝ) < 65 / 1000)
  have hxr : ((1623 / 10 : ℝ) ^ 2 / 10628 + (204 / 10 : ℝ) ^ 2 / 4896) / (65 / 1000 : ℝ) ^ 2 =
      272446700 / 449033 := by norm_num
  have hxo : ((384 / 10 : ℝ) ^ 2 / 4947 + (194 / 10 : ℝ) ^ 2 / 2479) / (65 / 1000 : ℝ) ^ 2 =
      73563828800 / 690850199 := by norm_num
  have hxro : ((205 / 10 : ℝ) ^ 2 / 2326 + (373 / 10 : ℝ) ^ 2 / 6063) / (65 / 1000 : ℝ) ^ 2 =
      115682325800 / 1191664461 := by norm_num
  have hxd : ((124 / 10 : ℝ) ^ 2 / 1673 + (10 : ℝ) ^ 2 / 1702) / (65 / 1000 : ℝ) ^ 2 =
      8579990400 / 240609187 := by norm_num
  rw [hzr_eq, Real.sq_sqrt (by positivity), hxr] at htr2 hzr1
  rw [hzo_eq, Real.sq_sqrt (by positivity), hxo] at hto2 hzo1
  rw [hzro_eq, Real.sq_sqrt (by positivity), hxro] at htro2 hzro1
  rw [hzd_eq, Real.sq_sqrt (by positivity), hxd] at htd2 hzd1
  rw [hzr_eq, hxr, hzo_eq, hxo, hzro_eq, hxro, hzd_eq, hxd]
  have hmr2 := chi2_two_sided_match_to_std (by norm_num) (by norm_num) htr2
  have hmr1 := chi2_one_sided_match_to_std (by norm_num) (by norm_num) hzr1
  have hmo2 := chi2_two_sided_match_to_std (by norm_num) (by norm_num) hto2
  have hmo1 := chi2_one_sided_match_to_std (by norm_num) (by norm_num) hzo1
  have hmro2 := chi2_two_sided_match_to_std (by norm_num) (by norm_num) htro2
  have hmro1 := chi2_one_sided_match_to_std (by norm_num) (by norm_num) hzro1
  have hmd2 := chi2_two_sided_match_to_std (by norm_num) (by norm_num) htd2
  have hmd1 := chi2_one_sided_match_to_std (by norm_num) (by norm_num) hzd1
  have hr2 := chi2_rat_shrinkage_step 272446700 449033 (55 / 10000) (65 / 10000) 2
    (2449663 / 100000) (2449664 / 100000) (24472 / 1000) (2447201 / 100000)
    (1515867 / 1000000) (1634561 / 1000000) hmr2
  have hr1 := chi2_rat_shrinkage_step 272446700 449033 (65 / 10000) (75 / 10000) 1
    (24472 / 1000) (2447201 / 100000) (2444737 / 100000) (2444738 / 100000)
    (817281 / 500000) (1762417 / 1000000) hmr1
  have ho2 := chi2_rat_shrinkage_step 73563828800 690850199 (235 / 10000) (245 / 10000) 2
    (1007656 / 100000) (1007657 / 100000) (1006624 / 100000) (1006625 / 100000)
    (85139 / 62500) (276007 / 200000) hmo2
  have ho1 := chi2_rat_shrinkage_step 73563828800 690850199 (305 / 10000) (315 / 10000) 1
    (1000433 / 100000) (1000434 / 100000) (999401 / 100000) (999402 / 100000)
    (149149 / 100000) (1510851 / 1000000) hmo1
  have hro2 := chi2_rat_shrinkage_step 115682325800 1191664461 (255 / 10000) (265 / 10000) 2
    (960148 / 100000) (960149 / 100000) (959163 / 100000) (959164 / 100000)
    (339321 / 250000) (68671 / 50000) hmro2
  have hro1 := chi2_rat_shrinkage_step 115682325800 1191664461 (325 / 10000) (335 / 10000) 1
    (953251 / 100000) (953252 / 100000) (952266 / 100000) (952267 / 100000)
    (1473977 / 1000000) (1491373 / 1000000) hmro1
  have hd2 := chi2_rat_shrinkage_step 8579990400 240609187 (565 / 10000) (575 / 10000) 2
    (563416 / 100000) (563417 / 100000) (562818 / 100000) (562819 / 100000)
    (1277277 / 1000000) (40083 / 31250) hmd2
  have hd1 := chi2_rat_shrinkage_step 8579990400 240609187 (765 / 10000) (775 / 10000) 1
    (551472 / 100000) (551473 / 100000) (550875 / 100000) (550876 / 100000)
    (1388121 / 1000000) (696921 / 500000) hmd1
  norm_num at hr2 hr1 ho2 ho1 hro2 hro1 hd2 hd1 ⊢
  exact ⟨hr2, hr1, ho2, ho1, hro2, hro1, hd2, hd1⟩

/-- Appendix B (`app:twoway`, Null calibration): for `σ = 0.065` and Dave Foutz's two-way
career record `(12.8 WAR / 4,859 PA, 22.7 WAR / 8,425 BF)`, matching the `χ²_2` tail survival
probability to two-sided `χ²_1` and one-sided normal shrinks `Z_{1/2,2D}` by `8.09%` (`≈ 8.1%`)
two-sided (in `(0.0805, 0.0815)`) and `11.35%` (`≈ 11.4%` rounded to 1 d.p., in `(0.1134, 0.1137)`)
one-sided. -/
theorem paper_foutz_chi2_calibration_example
    {tf2 zf1 : ℝ}
    (htf2 :
      (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | tf2 ≤ p.1 ^ 2 / (65 / 1000 : ℝ) ^ 2} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (128 / 10) 4859 (227 / 10) 8425 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2})
    (hzf1 :
      gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩ {z | zf1 * (65 / 1000) ≤ z} =
        (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩).prod
          (gaussianReal 0 ⟨(65 / 1000 : ℝ) ^ 2, sq_nonneg _⟩)
          {p | (Z_twoway (128 / 10) 4859 (227 / 10) 8425 (1 / 2) / (65 / 1000)) ^ 2 ≤
            (p.1 ^ 2 + p.2 ^ 2) / (65 / 1000 : ℝ) ^ 2}) :
    ((0.0805 : ℝ) < 1 - Real.sqrt tf2 / (Z_twoway (128 / 10) 4859 (227 / 10) 8425 (1 / 2) / (65 / 1000)) ∧
     1 - Real.sqrt tf2 / (Z_twoway (128 / 10) 4859 (227 / 10) 8425 (1 / 2) / (65 / 1000)) < (0.0815 : ℝ)) ∧
    ((0.1134 : ℝ) < 1 - zf1 / (Z_twoway (128 / 10) 4859 (227 / 10) 8425 (1 / 2) / (65 / 1000)) ∧
     1 - zf1 / (Z_twoway (128 / 10) 4859 (227 / 10) 8425 (1 / 2) / (65 / 1000)) < (0.1137 : ℝ)) := by
  have hzf_eq := z_twoway_half_div_eq_sqrt
    (by norm_num : (0 : ℝ) ≤ 128 / 10) (by norm_num : (0 : ℝ) ≤ 227 / 10)
    (by norm_num : (0 : ℝ) < 4859) (by norm_num : (0 : ℝ) < 8425) (by norm_num : (0 : ℝ) < 65 / 1000)
  have hxf : ((128 / 10 : ℝ) ^ 2 / 4859 + (227 / 10 : ℝ) ^ 2 / 8425) / (65 / 1000 : ℝ) ^ 2 =
      478048752 / 21287279 := by norm_num
  rw [hzf_eq, Real.sq_sqrt (by positivity), hxf] at htf2 hzf1
  rw [hzf_eq, hxf]
  have hmf2 := chi2_two_sided_match_to_std (by norm_num) (by norm_num) htf2
  have hmf1 := chi2_one_sided_match_to_std (by norm_num) (by norm_num) hzf1
  have hf2 := chi2_rat_shrinkage_step 478048752 21287279 (805 / 10000) (815 / 10000) 2
    (21787 / 5000) (435741 / 100000) (217633 / 50000) (435267 / 100000)
    (1242193 / 1000000) (1245401 / 1000000) hmf2
  have hf1 := chi2_rat_shrinkage_step 478048752 21287279 (1134 / 10000) (1137 / 10000) 1
    (420149 / 100000) (8403 / 2000) (420007 / 100000) (52501 / 12500)
    (337559 / 250000) (1351243 / 1000000) hmf1
  norm_num at hf2 hf1 ⊢
  exact ⟨hf2, hf1⟩

/-- Section 3.5 (`sec:twoway_theory`): multi-season conservativeness for concurrent two-way
careers (`α ∈ [0, 1)`). When two roles share `S` concurrent seasons with non-negative WAR
`w₁ j, w₂ j ≥ 0` and each role accumulates exposure `N_k ≥ S * E`, adding the roles across
separate coordinates (`Z_{α,2D}`) is weakly below adding both roles' WAR within each equal-exposure
season before applying the convex `γ`-th power (`γ = 1/(1-α)`). -/
theorem concurrent_career_superadditive {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w₁ w₂ : ι → ℝ) {E N₁ N₂ α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1)
    (hw₁ : ∀ j ∈ s, 0 ≤ w₁ j) (hw₂ : ∀ j ∈ s, 0 ≤ w₂ j)
    (hE : 0 < E) (hN₁ : (s.card : ℝ) * E ≤ N₁) (hN₂ : (s.card : ℝ) * E ≤ N₂) :
    E ^ (gamma α - 1) *
        (Z_twoway (∑ j ∈ s, w₁ j) N₁ (∑ j ∈ s, w₂ j) N₂ α) ^ gamma α ≤
      ∑ j ∈ s, (w₁ j + w₂ j) ^ gamma α ∧
    E ^ α * Z_twoway (∑ j ∈ s, w₁ j) N₁ (∑ j ∈ s, w₂ j) N₂ α ≤
      (∑ j ∈ s, (w₁ j + w₂ j) ^ gamma α) ^ (1 / gamma α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr h1
  have hS : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hSE : 0 < (s.card : ℝ) * E := mul_pos hS hE
  have hN₁_pos : 0 < N₁ := hSE.trans_le hN₁
  have hN₂_pos : 0 < N₂ := hSE.trans_le hN₂
  have hg_pos : 0 < gamma α := gamma_pos h1
  have hg_ge1 : 1 ≤ gamma α := by
    unfold gamma
    exact (one_le_div h1α).mpr (by linarith)
  have hg_sub_nn : 0 ≤ gamma α - 1 := sub_nonneg.mpr hg_ge1
  have hαg : α * gamma α = gamma α - 1 := by
    unfold gamma
    field_simp [h1α.ne']
    ring
  have hW₁ : 0 ≤ ∑ j ∈ s, w₁ j := Finset.sum_nonneg hw₁
  have hW₂ : 0 ≤ ∑ j ∈ s, w₂ j := Finset.sum_nonneg hw₂
  have role_bound : ∀ (w : ι → ℝ) (N : ℝ),
      (∀ j ∈ s, 0 ≤ w j) → (s.card : ℝ) * E ≤ N →
      E ^ (gamma α - 1) * (Z_alpha (∑ j ∈ s, w j) N α) ^ gamma α ≤
        ∑ j ∈ s, w j ^ gamma α := by
    intro w N hw hN
    have hW : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg hw
    have hN_pos : 0 < N := hSE.trans_le hN
    have hZ_eq : (Z_alpha (∑ j ∈ s, w j) N α) ^ gamma α =
        (∑ j ∈ s, w j) ^ gamma α / N ^ (gamma α - 1) := by
      unfold Z_alpha
      rw [Real.div_rpow hW (Real.rpow_nonneg hN_pos.le α), ← Real.rpow_mul hN_pos.le, hαg]
    have hpow_SE : (s.card : ℝ) ^ (gamma α - 1) * E ^ (gamma α - 1) ≤ N ^ (gamma α - 1) := by
      rw [← Real.mul_rpow hS.le hE.le]
      exact Real.rpow_le_rpow hSE.le hN hg_sub_nn
    have hpow_E : 0 < E ^ (gamma α - 1) := Real.rpow_pos_of_pos hE _
    have hpow_S : 0 < (s.card : ℝ) ^ (gamma α - 1) := Real.rpow_pos_of_pos hS _
    have hpm := (power_mean_season_bound s hs w h0 h1 hw).1
    rw [(power_mean_season_bound s hs w h0 h1 hw).2] at hpm
    have hpm_nn : 0 ≤ (∑ j ∈ s, w j) / (s.card : ℝ) ^ α :=
      div_nonneg hW (Real.rpow_nonneg hS.le α)
    have hpm_pow : ((∑ j ∈ s, w j) / (s.card : ℝ) ^ α) ^ gamma α ≤
        ((∑ j ∈ s, w j ^ gamma α) ^ (1 / gamma α)) ^ gamma α :=
      Real.rpow_le_rpow hpm_nn hpm hg_pos.le
    have hsum_nn : 0 ≤ ∑ j ∈ s, w j ^ gamma α :=
      Finset.sum_nonneg fun j hj => Real.rpow_nonneg (hw j hj) _
    rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hg_pos.ne', Real.rpow_one] at hpm_pow
    rw [Real.div_rpow hW (Real.rpow_nonneg hS.le α), ← Real.rpow_mul hS.le, hαg] at hpm_pow
    have hfrac : E ^ (gamma α - 1) * ((∑ j ∈ s, w j) ^ gamma α / N ^ (gamma α - 1)) ≤
        (∑ j ∈ s, w j) ^ gamma α / (s.card : ℝ) ^ (gamma α - 1) := by
      have hdiv : (∑ j ∈ s, w j) ^ gamma α / N ^ (gamma α - 1) ≤
          (∑ j ∈ s, w j) ^ gamma α / ((s.card : ℝ) ^ (gamma α - 1) * E ^ (gamma α - 1)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hW _) (mul_pos hpow_S hpow_E) hpow_SE
      have hmul := mul_le_mul_of_nonneg_left hdiv hpow_E.le
      calc E ^ (gamma α - 1) * ((∑ j ∈ s, w j) ^ gamma α / N ^ (gamma α - 1))
          ≤ E ^ (gamma α - 1) * ((∑ j ∈ s, w j) ^ gamma α / ((s.card : ℝ) ^ (gamma α - 1) * E ^ (gamma α - 1))) := hmul
        _ = (∑ j ∈ s, w j) ^ gamma α / (s.card : ℝ) ^ (gamma α - 1) := by
            field_simp [hpow_E.ne', hpow_S.ne']
    rw [hZ_eq]
    exact hfrac.trans hpm_pow
  have htw : (Z_twoway (∑ j ∈ s, w₁ j) N₁ (∑ j ∈ s, w₂ j) N₂ α) ^ gamma α =
      Z_alpha (∑ j ∈ s, w₁ j) N₁ α ^ gamma α +
        Z_alpha (∑ j ∈ s, w₂ j) N₂ α ^ gamma α := by
    rw [Z_twoway_both_nonneg hW₁ hW₂ hN₁_pos hN₂_pos h1]
    have hsum_nn : 0 ≤ Z_alpha (∑ j ∈ s, w₁ j) N₁ α ^ gamma α +
        Z_alpha (∑ j ∈ s, w₂ j) N₂ α ^ gamma α :=
      add_nonneg (Real.rpow_nonneg (div_nonneg hW₁ (Real.rpow_nonneg hN₁_pos.le α)) _)
        (Real.rpow_nonneg (div_nonneg hW₂ (Real.rpow_nonneg hN₂_pos.le α)) _)
    rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hg_pos.ne', Real.rpow_one]
  have hr1 := role_bound w₁ N₁ hw₁ hN₁
  have hr2 := role_bound w₂ N₂ hw₂ hN₂
  have hsuper : ∑ j ∈ s, (w₁ j ^ gamma α + w₂ j ^ gamma α) ≤
      ∑ j ∈ s, (w₁ j + w₂ j) ^ gamma α :=
    Finset.sum_le_sum fun j hj => concurrent_season_superadditive (hw₁ j hj) (hw₂ j hj) hg_ge1
  have hmain : E ^ (gamma α - 1) *
      (Z_twoway (∑ j ∈ s, w₁ j) N₁ (∑ j ∈ s, w₂ j) N₂ α) ^ gamma α ≤
      ∑ j ∈ s, (w₁ j + w₂ j) ^ gamma α := by
    rw [htw, mul_add]
    calc E ^ (gamma α - 1) * Z_alpha (∑ j ∈ s, w₁ j) N₁ α ^ gamma α +
          E ^ (gamma α - 1) * Z_alpha (∑ j ∈ s, w₂ j) N₂ α ^ gamma α
        ≤ ∑ j ∈ s, w₁ j ^ gamma α + ∑ j ∈ s, w₂ j ^ gamma α := add_le_add hr1 hr2
      _ = ∑ j ∈ s, (w₁ j ^ gamma α + w₂ j ^ gamma α) := by rw [← Finset.sum_add_distrib]
      _ ≤ ∑ j ∈ s, (w₁ j + w₂ j) ^ gamma α := hsuper
  refine ⟨hmain, ?_⟩
  have hZtw_nn : 0 ≤ Z_twoway (∑ j ∈ s, w₁ j) N₁ (∑ j ∈ s, w₂ j) N₂ α := by
    rw [Z_twoway_both_nonneg hW₁ hW₂ hN₁_pos hN₂_pos h1]
    exact Real.rpow_nonneg (add_nonneg
      (Real.rpow_nonneg (div_nonneg hW₁ (Real.rpow_nonneg hN₁_pos.le α)) _)
      (Real.rpow_nonneg (div_nonneg hW₂ (Real.rpow_nonneg hN₂_pos.le α)) _)) _
  have hprod_nn : 0 ≤ E ^ α * Z_twoway (∑ j ∈ s, w₁ j) N₁ (∑ j ∈ s, w₂ j) N₂ α :=
    mul_nonneg (Real.rpow_nonneg hE.le α) hZtw_nn
  have hpow : (E ^ α * Z_twoway (∑ j ∈ s, w₁ j) N₁ (∑ j ∈ s, w₂ j) N₂ α) ^ gamma α ≤
      ∑ j ∈ s, (w₁ j + w₂ j) ^ gamma α := by
    rw [Real.mul_rpow (Real.rpow_nonneg hE.le α) hZtw_nn, ← Real.rpow_mul hE.le, hαg]
    exact hmain
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn _) hpow (one_div_pos.mpr hg_pos).le
  rwa [← Real.rpow_mul hprod_nn, mul_one_div_cancel hg_pos.ne', Real.rpow_one] at hinv

/-- Remark 2 (`rem:envelope`): the running maximum `Z_α^* = max_{s < k : n_s ≥ n_min} W_s / n_s^α`
is monotone in the career-checkpoint horizon `k₁ ≤ k₂`. -/
theorem rem_envelope_mono_checkpoints (W N : ℕ → ℝ) (α n_min : ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂)
    (hs₁ : ((Finset.range k₁).filter (fun s => n_min ≤ N s)).Nonempty) :
    ((Finset.range k₁).filter (fun s => n_min ≤ N s)).sup' hs₁ (fun j => Z_alpha (W j) (N j) α) ≤
      ((Finset.range k₂).filter (fun s => n_min ≤ N s)).sup'
        (hs₁.mono (Finset.filter_subset_filter _ (Finset.range_mono hk)))
        (fun j => Z_alpha (W j) (N j) α) :=
  Finset.sup'_mono (fun j => Z_alpha (W j) (N j) α)
    (Finset.filter_subset_filter _ (Finset.range_mono hk)) hs₁

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): sign equivalence for the right/within derivative of
`Z_alpha_floored` on `[1, ∞)` (`0 < d_+ Z_α/dN ↔ r_marg > α (W/N)`), assuming only
right-differentiability (`HasDerivWithinAt` on `Ici 1`) at `N = 1`. -/
theorem prop_alpha_floored_derivWithin_pos_iff {W : ℝ → ℝ} {r_marg N α : ℝ}
    (hW : HasDerivWithinAt W r_marg (Ici 1) N) (hN : 1 ≤ N) :
    0 < derivWithin (fun n => Z_alpha_floored (W n) n α) (Ici 1) N ↔
      α * (W N / N) < r_marg := by
  have hd : HasDerivWithinAt (fun n => Z_alpha_floored (W n) n α)
      (N ^ (-α) * (r_marg - α * (W N / N))) (Ici 1) N :=
    prop_alpha_floored_hasDerivWithinAt hW hN
  rw [hd.derivWithin (uniqueDiffOn_Ici 1 N hN)]
  rw [mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos (by linarith : 0 < N) _), sub_pos]

/-- Proposition 1 (`prop:alpha`, Sec. 3.1): why Proposition 1 uses the right derivative at
`N = 1`—whenever `α * W(1) ≠ 0`, `Z_alpha_floored` is not two-sided differentiable at `N = 1`. -/
theorem Z_alpha_floored_not_differentiableAt_one {W : ℝ → ℝ} {r_marg α : ℝ}
    (hW : HasDerivAt W r_marg 1) (hαW : α * W 1 ≠ 0) :
    ¬ DifferentiableAt ℝ (fun n => Z_alpha_floored (W n) n α) 1 := by
  intro hd
  have hright : HasDerivWithinAt (fun n => Z_alpha_floored (W n) n α)
      (r_marg - α * W 1) (Ici 1) 1 := by
    simpa using prop_alpha_floored_hasDerivWithinAt (α := α) hW.hasDerivWithinAt le_rfl
  have hleft : HasDerivWithinAt (fun n => Z_alpha_floored (W n) n α) r_marg (Iic 1) 1 :=
    (hW.hasDerivWithinAt (s := Iic 1)).congr
      (fun _ hn => z_alpha_floored_of_le_one hn) (z_alpha_floored_of_le_one le_rfl)
  have hdr := hright.derivWithin (uniqueDiffOn_Ici 1 1 (left_mem_Ici (a := (1 : ℝ))))
  have hdr' := (hd.hasDerivAt.hasDerivWithinAt (s := Ici 1)).derivWithin
    (uniqueDiffOn_Ici 1 1 (left_mem_Ici (a := (1 : ℝ))))
  have hdl := hleft.derivWithin (uniqueDiffOn_Iic 1 1 (right_mem_Iic (a := (1 : ℝ))))
  have hdl' := (hd.hasDerivAt.hasDerivWithinAt (s := Iic 1)).derivWithin
    (uniqueDiffOn_Iic 1 1 (right_mem_Iic (a := (1 : ℝ))))
  apply hαW
  linarith

/-- Sec. 1 (`WAA`) & Proposition 6 (`prop:null`): for `α = 0` (`Z_{0,r₀} = W - r₀ N`), an
additional block `ΔN > 0` strictly lowers the score iff `ΔW / ΔN < r₀` (so seasons above
replacement `ΔW > 0` still lower `WAA` whenever below average `r₀`). -/
theorem prop_null_discrete_zero_lt_iff {W N ΔW ΔN r₀ : ℝ} (hΔN : 0 < ΔN) :
    Z_null (W + ΔW) (N + ΔN) r₀ 0 < Z_null W N r₀ 0 ↔ ΔW / ΔN < r₀ := by
  unfold Z_null
  simp only [Real.rpow_zero, div_one]
  rw [div_lt_iff₀ hΔN]
  constructor <;> intro h <;> linarith

/-! ### 15.20 Remaining Inline Prose Numerical Comparisons (Sec. 4, Sec. 6.1–6.2, App. F, App. H) -/

/-- Remaining inline prose numerical comparisons in `zwar_paper.tex`:
* Section 4 (`sec:gamma`, L348): World Series unrounded gain ratio `10.47 / 4.13 ∈ (2.53, 2.54)`
  (rounds to `2.5`).
* Section 6.1 (`sec:hitters`, L580): Pete Rose (`79.6 WAR` in `15,890 PA`) vs. Joe DiMaggio
  (`78.9 WAR` in `7,672 PA`)—Rose leads at `α = 0` (`79.6 > 78.9`), while DiMaggio leads at
  `α = 1/5` (`13.19` vs. `11.50`, in `(13.185, 13.195)` and `(11.495, 11.505)`) and `α = 1/2`
  (rank gaps `143 - 27 = 116` and `61 - 39 = 22`).
* Section 6.2 (`sec:pitchers`, L629), Appendix F (`app:units`, L1118 & L1120), & Appendix H
  (`app:uncert`, L1149): Clayton Kershaw (`78.1 WAR`, `11,279 BF`, `2,855.1 IP = 2855 + 1/3`) vs.
  Greg Maddux (`104.8 WAR`, `20,421 BF`, `5,008.1 IP = 5008 + 1/3`):
  - `BF / IP` ratios: `3.95` (in `(3.950, 3.951)`) vs. `4.08` (in `(4.077, 4.078)`);
  - `Z_{1/2}` under `BF`: Kershaw ahead of Maddux (`0.735` vs. `0.733`, gap `≈ 0.002 < 0.005`);
  - `WAR / √IP` reversal: Kershaw behind Maddux (`1.462` vs. `1.481`);
  - `Z_{1/5}` under `BF`: Kershaw behind Maddux (`12.08` vs. `14.40`). -/
theorem paper_inline_comparison_examples :
    -- Sec. 4 (L348): World Series unrounded gain ratio 10.47 / 4.13
    ((253 / 100 : ℝ) < (1047 / 100 : ℝ) / (413 / 100 : ℝ) ∧
      (1047 / 100 : ℝ) / (413 / 100 : ℝ) < (254 / 100 : ℝ)) ∧
    -- Sec. 6.1 (L580): Pete Rose vs. Joe DiMaggio
    Z_alpha (789 / 10) 7672 0 < Z_alpha (796 / 10) 15890 0 ∧
    ((13185 / 1000 : ℝ) < Z_alpha (789 / 10) 7672 (1 / 5) ∧
      Z_alpha (789 / 10) 7672 (1 / 5) < (13195 / 1000 : ℝ)) ∧
    ((11495 / 1000 : ℝ) < Z_alpha (796 / 10) 15890 (1 / 5) ∧
      Z_alpha (796 / 10) 15890 (1 / 5) < (11505 / 1000 : ℝ)) ∧
    Z_alpha (796 / 10) 15890 (1 / 5) < Z_alpha (789 / 10) 7672 (1 / 5) ∧
    Z_alpha (796 / 10) 15890 (1 / 2) < Z_alpha (789 / 10) 7672 (1 / 2) ∧
    ((143 : ℕ) - 27 = 116 ∧ (61 : ℕ) - 39 = 22) ∧
    -- App. F (L1118): Kershaw vs. Maddux BF / IP
    ((3950 / 1000 : ℝ) < (11279 : ℝ) / (2855 + 1 / 3 : ℝ) ∧
      (11279 : ℝ) / (2855 + 1 / 3 : ℝ) < (3951 / 1000 : ℝ)) ∧
    ((4077 / 1000 : ℝ) < (20421 : ℝ) / (5008 + 1 / 3 : ℝ) ∧
      (20421 : ℝ) / (5008 + 1 / 3 : ℝ) < (4078 / 1000 : ℝ)) ∧
    (11279 : ℝ) / (2855 + 1 / 3 : ℝ) < (20421 : ℝ) / (5008 + 1 / 3 : ℝ) ∧
    -- App. F (L1120) & App. H (L1149): Kershaw vs. Maddux Z_{1/2} under BF
    ((7350 / 10000 : ℝ) < Z_alpha (781 / 10) 11279 (1 / 2) ∧
      Z_alpha (781 / 10) 11279 (1 / 2) < (7355 / 10000 : ℝ)) ∧
    ((7330 / 10000 : ℝ) < Z_alpha (1048 / 10) 20421 (1 / 2) ∧
      Z_alpha (1048 / 10) 20421 (1 / 2) < (7335 / 10000 : ℝ)) ∧
    Z_alpha (1048 / 10) 20421 (1 / 2) < Z_alpha (781 / 10) 11279 (1 / 2) ∧
    ((15 / 10000 : ℝ) < Z_alpha (781 / 10) 11279 (1 / 2) - Z_alpha (1048 / 10) 20421 (1 / 2) ∧
      Z_alpha (781 / 10) 11279 (1 / 2) - Z_alpha (1048 / 10) 20421 (1 / 2) < (25 / 10000 : ℝ)) ∧
    -- App. F (L1120): Kershaw vs. Maddux WAR / √IP reversal
    ((14615 / 10000 : ℝ) < (781 / 10 : ℝ) / Real.sqrt (2855 + 1 / 3) ∧
      (781 / 10 : ℝ) / Real.sqrt (2855 + 1 / 3) < (14620 / 10000 : ℝ)) ∧
    ((14805 / 10000 : ℝ) < (1048 / 10 : ℝ) / Real.sqrt (5008 + 1 / 3) ∧
      (1048 / 10 : ℝ) / Real.sqrt (5008 + 1 / 3) < (14810 / 10000 : ℝ)) ∧
    (781 / 10 : ℝ) / Real.sqrt (2855 + 1 / 3) < (1048 / 10 : ℝ) / Real.sqrt (5008 + 1 / 3) ∧
    -- Sec. 6.2 (L629): Kershaw vs. Maddux Z_{1/5} under BF
    ((12080 / 1000 : ℝ) < Z_alpha (781 / 10) 11279 (1 / 5) ∧
      Z_alpha (781 / 10) 11279 (1 / 5) < (12085 / 1000 : ℝ)) ∧
    ((14395 / 1000 : ℝ) < Z_alpha (1048 / 10) 20421 (1 / 5) ∧
      Z_alpha (1048 / 10) 20421 (1 / 5) < (14405 / 1000 : ℝ)) ∧
    Z_alpha (781 / 10) 11279 (1 / 5) < Z_alpha (1048 / 10) 20421 (1 / 5) := by
  have hdim_5_lo := z_fifth_gt (W := 789 / 10) (N := 7672) (l := 13185 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdim_5_hi := z_fifth_lt (W := 789 / 10) (N := 7672) (u := 13195 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrose_5_lo := z_fifth_gt (W := 796 / 10) (N := 15890) (l := 11495 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrose_5_hi := z_fifth_lt (W := 796 / 10) (N := 15890) (u := 11505 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdim_2_lo := z_half_gt (W := 789 / 10) (N := 7672) (l := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrose_2_hi := z_half_lt (W := 796 / 10) (N := 15890) (u := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hker_bf2_lo := z_half_gt (W := 781 / 10) (N := 11279) (l := 7350 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hker_bf2_hi := z_half_lt (W := 781 / 10) (N := 11279) (u := 7355 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmad_bf2_lo := z_half_gt (W := 1048 / 10) (N := 20421) (l := 7330 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmad_bf2_hi := z_half_lt (W := 1048 / 10) (N := 20421) (u := 7335 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hker_ip_eq : (781 / 10 : ℝ) / Real.sqrt (2855 + 1 / 3) =
      Z_alpha (781 / 10) (2855 + 1 / 3) (1 / 2) := by
    unfold Z_alpha; rw [← Real.sqrt_eq_rpow]
  have hmad_ip_eq : (1048 / 10 : ℝ) / Real.sqrt (5008 + 1 / 3) =
      Z_alpha (1048 / 10) (5008 + 1 / 3) (1 / 2) := by
    unfold Z_alpha; rw [← Real.sqrt_eq_rpow]
  have hker_ip_lo := z_half_gt (W := 781 / 10) (N := 2855 + 1 / 3) (l := 14615 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hker_ip_hi := z_half_lt (W := 781 / 10) (N := 2855 + 1 / 3) (u := 14620 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmad_ip_lo := z_half_gt (W := 1048 / 10) (N := 5008 + 1 / 3) (l := 14805 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmad_ip_hi := z_half_lt (W := 1048 / 10) (N := 5008 + 1 / 3) (u := 14810 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hker_5_lo := z_fifth_gt (W := 781 / 10) (N := 11279) (l := 12080 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hker_5_hi := z_fifth_lt (W := 781 / 10) (N := 11279) (u := 12085 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmad_5_lo := z_fifth_gt (W := 1048 / 10) (N := 20421) (l := 14395 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmad_5_hi := z_fifth_lt (W := 1048 / 10) (N := 20421) (u := 14405 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩,
    by unfold Z_alpha; norm_num,
    ⟨hdim_5_lo, hdim_5_hi⟩, ⟨hrose_5_lo, hrose_5_hi⟩, by linarith only [hrose_5_hi, hdim_5_lo],
    by linarith only [hrose_2_hi, hdim_2_lo], ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    ⟨hker_bf2_lo, hker_bf2_hi⟩, ⟨hmad_bf2_lo, hmad_bf2_hi⟩,
    by linarith only [hmad_bf2_hi, hker_bf2_lo],
    ⟨by linarith only [hker_bf2_lo, hmad_bf2_hi], by linarith only [hker_bf2_hi, hmad_bf2_lo]⟩,
    ⟨by rw [hker_ip_eq]; exact hker_ip_lo, by rw [hker_ip_eq]; exact hker_ip_hi⟩,
    ⟨by rw [hmad_ip_eq]; exact hmad_ip_lo, by rw [hmad_ip_eq]; exact hmad_ip_hi⟩,
    by rw [hker_ip_eq, hmad_ip_eq]; linarith only [hker_ip_hi, hmad_ip_lo],
    ⟨hker_5_lo, hker_5_hi⟩, ⟨hmad_5_lo, hmad_5_hi⟩, by linarith only [hker_5_hi, hmad_5_lo]⟩

end ZwarProofs

