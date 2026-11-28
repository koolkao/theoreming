import Mathlib

/-!
# Uniform random signs: Hoeffding by counting, and a smoothed small-ball identity

For a vector `c` of reals and uniformly random signs:
* `hoeffding`, `hoeffding_abs`: the number of `t : Fin k → Bool` with `∑ sg (t p) * c p ≥ μ`
  (resp. `|·| ≥ μ`) is at most `2^k exp(-μ²/(2V))` (resp. twice that) when `∑ c p² ≤ V`;
  proved by counting (exponential moment, `cosh x ≤ exp(x²/2)`), no measure theory.
* `avg_schwartz` (smoothed small-ball identity): for a Schwartz function `ψ`,
  `2^{-|ι|} ∑_{b : ι → ℤˣ} ψ(∑ b i c i) = ∫ 𝓕ψ(ξ) ∏ cos(2π ξ c i) dξ`
  (Fourier inversion plus `∑_b exp(i ∑ b_i x_i) = ∏ 2 cos x_i`). This is the starting point of
  local limit / small-ball estimates for Rademacher sums.

Origin: Left to Solve PR #7746 (Erdős 525, Kashin's theorem), by @koolkao, merged 27 Nov 2026;
extracted unchanged apart from the namespace.
-/

open Finset MeasureTheory Real FourierTransform

noncomputable section

namespace Theoreming.SignSums

/-- Fourier inversion for a Schwartz function, written as an integral. -/
lemma schwartz_inv (ψ : SchwartzMap ℝ ℂ) (x : ℝ) :
    ψ x = ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 (ψ : ℝ → ℂ) ξ := by
  have h := ψ.continuous.fourierInv_fourier_eq ψ.integrable (by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).integrable)
  have := congrFun h x
  rw [← this, Real.fourierInv_eq']
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 1; ext ξ; congr 3; push_cast; ring

/-- The sum of `exp (2π i ξ u c)` over the two signs `u`. -/
lemma sum_units_exp (ξ c : ℝ) :
    ∑ u : ℤˣ, Complex.exp (↑(2 * π * ξ * (((u : ℤ) : ℝ) * c)) * Complex.I)
      = 2 * (Real.cos (2 * π * ξ * c) : ℂ) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from by decide]
  rw [Finset.sum_pair (by decide)]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

/-- Averaging a character over sign vectors gives a product of cosines. -/
lemma sum_signs_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (ξ : ℝ) :
    ∑ b : ι → ℤˣ, Complex.exp (↑(2 * π * ξ * ∑ i, ((b i : ℤ) : ℝ) * c i) * Complex.I)
      = ∏ i, 2 * (Real.cos (2 * π * ξ * c i) : ℂ) := by
  have : ∀ b : ι → ℤˣ, Complex.exp (↑(2 * π * ξ * ∑ i, ((b i : ℤ) : ℝ) * c i) * Complex.I)
      = ∏ i, Complex.exp (↑(2 * π * ξ * (((b i : ℤ) : ℝ) * c i)) * Complex.I) := by
    intro b
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun i (u : ℤˣ) =>
    Complex.exp (↑(2 * π * ξ * (((u : ℤ) : ℝ) * c i)) * Complex.I))]
  simp_rw [sum_units_exp]

/-- **Smoothed small-ball identity.** -/
theorem avg_schwartz {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : SchwartzMap ℝ ℂ) (c : ι → ℝ) :
    (∑ b : ι → ℤˣ, ψ (∑ i, ((b i : ℤ) : ℝ) * c i)) / 2 ^ Fintype.card ι
      = ∫ ξ : ℝ, 𝓕 (ψ : ℝ → ℂ) ξ * ∏ i, (Real.cos (2 * π * ξ * c i) : ℂ) := by
  have hint : ∀ b : ι → ℤˣ, Integrable (fun ξ : ℝ =>
      Complex.exp (↑(2 * π * ξ * ∑ i, ((b i : ℤ) : ℝ) * c i) * Complex.I)
        * 𝓕 (ψ : ℝ → ℂ) ξ) := by
    intro b
    have hF : Integrable (𝓕 (ψ : ℝ → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ).integrable
    refine hF.bdd_mul (c := 1) ?_ ?_
    · fun_prop
    · refine Filter.Eventually.of_forall (fun ξ => ?_)
      rw [Complex.norm_exp]
      simp
  simp_rw [schwartz_inv ψ]
  rw [← integral_finsetSum _ (fun b _ => hint b)]
  rw [div_eq_mul_inv, mul_comm, ← integral_const_mul]
  congr 1
  ext ξ
  rw [← Finset.sum_mul, sum_signs_exp c ξ, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  field_simp


open scoped Classical in
lemma card_filter_real {α : Type*} [Fintype α] (P : α → Prop) :
    ((univ.filter P).card : ℝ) = ∑ x, if P x then (1 : ℝ) else 0 := by
  rw [Finset.card_filter]; push_cast; rfl


def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> simp [sg]

lemma sum_exp_sign {k : ℕ} (c : Fin k → ℝ) (l : ℝ) :
    ∑ t : Fin k → Bool, Real.exp (l * ∑ p, sg (t p) * c p)
      = ∏ p, (2 * Real.cosh (l * c p)) := by
  have h : ∀ t : Fin k → Bool, Real.exp (l * ∑ p, sg (t p) * c p)
      = ∏ p, Real.exp (l * (sg (t p) * c p)) := by
    intro t; rw [← Real.exp_sum, Finset.mul_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun p (b : Bool) => Real.exp (l * (sg b * c p)))]
  congr 1; ext p
  simp only [Fintype.sum_bool, sg, ↓reduceIte, Bool.false_eq_true, Real.cosh_eq]
  ring_nf

open scoped Classical in
/-- **Hoeffding's inequality** for sign sums, by counting. -/
lemma hoeffding {k : ℕ} (c : Fin k → ℝ) (V : ℝ) (hV0 : 0 < V) (hV : ∑ p, c p ^ 2 ≤ V)
    (μ : ℝ) (hμ : 0 ≤ μ) :
    ((univ.filter fun t : Fin k → Bool => μ ≤ ∑ p, sg (t p) * c p).card : ℝ)
      ≤ 2 ^ k * Real.exp (-(μ ^ 2 / (2 * V))) := by
  set l := μ / V with hl
  have hl0 : 0 ≤ l := div_nonneg hμ hV0.le
  rw [card_filter_real]
  calc (∑ t : Fin k → Bool, if μ ≤ ∑ p, sg (t p) * c p then (1 : ℝ) else 0)
      ≤ ∑ t : Fin k → Bool, Real.exp (l * (∑ p, sg (t p) * c p - μ)) := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        split_ifs with h
        · exact Real.one_le_exp (mul_nonneg hl0 (by linarith))
        · exact (Real.exp_pos _).le
    _ = Real.exp (-(l * μ)) * ∑ t : Fin k → Bool, Real.exp (l * ∑ p, sg (t p) * c p) := by
        rw [Finset.mul_sum]; congr 1; ext t
        rw [← Real.exp_add]; ring_nf
    _ = Real.exp (-(l * μ)) * ∏ p, (2 * Real.cosh (l * c p)) := by rw [sum_exp_sign]
    _ ≤ Real.exp (-(l * μ)) * ∏ p, (2 * Real.exp ((l * c p) ^ 2 / 2)) := by
        gcongr with p
        exact Real.cosh_le_exp_half_sq _
    _ = 2 ^ k * Real.exp (-(l * μ) + l ^ 2 * (∑ p, c p ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.mul_sum, Finset.sum_div]
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        congr 2
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ 2 ^ k * Real.exp (-(μ ^ 2 / (2 * V))) := by
        gcongr
        rw [hl]
        have : ((μ / V) ^ 2 * ∑ p, c p ^ 2) / 2 ≤ ((μ / V) ^ 2 * V) / 2 := by gcongr
        have e : -(μ / V * μ) + ((μ / V) ^ 2 * V) / 2 = -(μ ^ 2 / (2 * V)) := by
          field_simp; ring
        linarith

open scoped Classical in
/-- Two-sided Hoeffding. -/
lemma hoeffding_abs {k : ℕ} (c : Fin k → ℝ) (V : ℝ) (hV0 : 0 < V) (hV : ∑ p, c p ^ 2 ≤ V)
    (μ : ℝ) (hμ : 0 ≤ μ) :
    ((univ.filter fun t : Fin k → Bool => μ ≤ |∑ p, sg (t p) * c p|).card : ℝ)
      ≤ 2 * (2 ^ k * Real.exp (-(μ ^ 2 / (2 * V)))) := by
  have h1 := hoeffding c V hV0 hV μ hμ
  have h2 := hoeffding (fun p => - c p) V hV0 (by simpa using hV) μ hμ
  simp only [mul_neg, Finset.sum_neg_distrib] at h2
  have hsub : (univ.filter fun t : Fin k → Bool => μ ≤ |∑ p, sg (t p) * c p|) ⊆
      (univ.filter fun t : Fin k → Bool => μ ≤ ∑ p, sg (t p) * c p) ∪
      (univ.filter fun t : Fin k → Bool => μ ≤ -∑ p, sg (t p) * c p) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
    rcases le_abs'.mp ht with h | h
    · right; linarith
    · left; exact h
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : ((univ.filter fun t : Fin k → Bool => μ ≤ |∑ p, sg (t p) * c p|).card : ℝ) ≤
      ((univ.filter fun t : Fin k → Bool => μ ≤ ∑ p, sg (t p) * c p).card : ℝ) +
      ((univ.filter fun t : Fin k → Bool => μ ≤ -∑ p, sg (t p) * c p).card : ℝ) := by
    exact_mod_cast hc
  linarith


end Theoreming.SignSums

end
