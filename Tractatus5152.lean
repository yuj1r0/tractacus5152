import LogicalProbability
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Tractatus5152

noncomputable section

/-- A finite probability distribution over `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  sum_eq_one : ∑ a, w a = 1

/-- Expectation of a real-valued observable under a finite distribution. -/
def FinDist.expect {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ a, μ.w a * f a

/-- Signed bias of a proposition/coin with truth probability `θ`: `Δ = θ - 1/2`. -/
def bias (θ : ℝ) : ℝ := θ - 1 / 2

/-- Probability that an outcome with bias `θ - 1/2` matches chosen polarity `c ∈ {-1, +1}`. -/
def matchProb (c θ : ℝ) : ℝ := 1 / 2 + c * bias θ

lemma matchProb_pos (θ : ℝ) : matchProb 1 θ = θ := by
  unfold matchProb bias; ring

lemma matchProb_neg (θ : ℝ) : matchProb (-1) θ = 1 - θ := by
  unfold matchProb bias; ring

/-- Master factorization: under an independent product distribution `μ × ν`,
    the overall match probability is `1/2 + E_ν[c] * E_μ[bias θ]`. -/
theorem match_prob_factorization
    {α γ : Type*} [Fintype α] [Fintype γ]
    (μ : FinDist α) (ν : FinDist γ)
    (θ : α → ℝ) (c : γ → ℝ) :
    (∑ p : α × γ, (μ.w p.1 * ν.w p.2) * matchProb (c p.2) (θ p.1))
      = 1 / 2 + ν.expect c * μ.expect (fun a => bias (θ a)) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a, ∑ g : γ, (μ.w a * ν.w g) * matchProb (c g) (θ a)
      = (1 / 2) * μ.w a * (∑ g : γ, ν.w g)
        + (μ.w a * bias (θ a)) * (∑ g : γ, ν.w g * c g) := by
    intro a
    simp_rw [matchProb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun g _ => ?_ <;> ring
  simp_rw [h1, ν.sum_eq_one, mul_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, μ.sum_eq_one, mul_one]
  unfold FinDist.expect
  ring

/-- Exact characterization: match probability equals `1/2` iff either the choice is
    polarity-blind (`E[c] = 0`) OR the ensemble is bias-balanced (`E[bias θ] = 0`). -/
theorem match_prob_eq_half_iff
    {α γ : Type*} [Fintype α] [Fintype γ]
    (μ : FinDist α) (ν : FinDist γ)
    (θ : α → ℝ) (c : γ → ℝ) :
    (∑ p : α × γ, (μ.w p.1 * ν.w p.2) * matchProb (c p.2) (θ p.1)) = 1 / 2
      ↔ ν.expect c = 0 ∨ μ.expect (fun a => bias (θ a)) = 0 := by
  rw [match_prob_factorization]
  constructor
  · intro h
    have hmul : ν.expect c * μ.expect (fun a => bias (θ a)) = 0 := by linarith
    exact mul_eq_zero.mp hmul
  · rintro (hc | hθ)
    · rw [hc, zero_mul, add_zero]
    · rw [hθ, mul_zero, add_zero]

/-- Uphill/downhill involution lemma: any weight-preserving involution `σ` that
    complements truth probabilities forces `E_μ[bias θ] = 0`.
    Note: `σ` does not even need to be fixed-point-free. -/
theorem expect_bias_eq_zero_of_involution
    {α : Type*} [Fintype α]
    (μ : FinDist α) (θ : α → ℝ)
    (σ : α → α) (hσ : Function.Involutive σ)
    (hw : ∀ a, μ.w (σ a) = μ.w a)
    (hθ : ∀ a, θ (σ a) = 1 - θ a) :
    μ.expect (fun a => bias (θ a)) = 0 := by
  let e : α ≃ α := ⟨σ, σ, hσ, hσ⟩
  have hneg : ∀ a, μ.w (e a) * bias (θ (e a)) = -(μ.w a * bias (θ a)) := by
    intro a
    change μ.w (σ a) * bias (θ (σ a)) = -(μ.w a * bias (θ a))
    rw [hw a, hθ a]
    unfold bias
    ring
  have hsum : μ.expect (fun a => bias (θ a)) = -μ.expect (fun a => bias (θ a)) := by
    unfold FinDist.expect
    calc ∑ a, μ.w a * bias (θ a)
        = ∑ a, μ.w (e a) * bias (θ (e a)) :=
          (Equiv.sum_comp e (fun a => μ.w a * bias (θ a))).symm
      _ = ∑ a, -(μ.w a * bias (θ a)) := Finset.sum_congr rfl fun a _ => hneg a
      _ = -(∑ a, μ.w a * bias (θ a)) := Finset.sum_neg_distrib
  linarith

/-- Strengthened Tractatus 5.152: works for arbitrary biased / compound propositions
    and ANY independent choice strategy `ν` (even deterministically picking `+1`). -/
theorem tractatus_5152_strengthened
    {α γ : Type*} [Fintype α] [Fintype γ]
    (μ : FinDist α) (ν : FinDist γ)
    (θ : α → ℝ) (c : γ → ℝ)
    (σ : α → α) (hσ : Function.Involutive σ)
    (hw : ∀ a, μ.w (σ a) = μ.w a)
    (hθ : ∀ a, θ (σ a) = 1 - θ a) :
    (∑ p : α × γ, (μ.w p.1 * ν.w p.2) * matchProb (c p.2) (θ p.1)) = 1 / 2 := by
  rw [match_prob_eq_half_iff]
  right
  exact expect_bias_eq_zero_of_involution μ θ σ hσ hw hθ

/-- Probability that two i.i.d. draws from the same coin/proposition agree. -/
def twoFlipAgree (θ : ℝ) : ℝ := θ ^ 2 + (1 - θ) ^ 2

lemma twoFlipAgree_eq (θ : ℝ) : twoFlipAgree θ = 1 / 2 + 2 * bias θ ^ 2 := by
  unfold twoFlipAgree bias; ring

/-- Two-flip expectation exposes the mean squared bias `2 * E[Δ²]`. -/
theorem expect_twoFlipAgree
    {α : Type*} [Fintype α] (μ : FinDist α) (θ : α → ℝ) :
    μ.expect (fun a => twoFlipAgree (θ a))
      = 1 / 2 + 2 * μ.expect (fun a => bias (θ a) ^ 2) := by
  unfold FinDist.expect
  have h : ∀ a, μ.w a * twoFlipAgree (θ a)
      = (1 / 2) * μ.w a + 2 * (μ.w a * bias (θ a) ^ 2) := by
    intro a; rw [twoFlipAgree_eq]; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sum_eq_one, mul_one]

theorem twoFlipAgree_ge_half
    {α : Type*} [Fintype α] (μ : FinDist α) (θ : α → ℝ) :
    1 / 2 ≤ μ.expect (fun a => twoFlipAgree (θ a)) := by
  rw [expect_twoFlipAgree]
  have h : 0 ≤ μ.expect (fun a => bias (θ a) ^ 2) := by
    unfold FinDist.expect
    exact Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (sq_nonneg _)
  linarith

/-- Sharpness boundary: two-flip agreement is `1/2` iff every proposition in the
    support of `μ` is genuinely unbiased (`θ a = 1/2`). -/
theorem twoFlipAgree_eq_half_iff_all_fair
    {α : Type*} [Fintype α] (μ : FinDist α) (θ : α → ℝ) :
    μ.expect (fun a => twoFlipAgree (θ a)) = 1 / 2
      ↔ ∀ a, μ.w a ≠ 0 → θ a = 1 / 2 := by
  rw [expect_twoFlipAgree]
  have hnonneg : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ μ.w a * bias (θ a) ^ 2 :=
    fun a _ => mul_nonneg (μ.nonneg a) (sq_nonneg _)
  constructor
  · intro h a hwa
    have hsum : ∑ b : α, μ.w b * bias (θ b) ^ 2 = 0 := by
      unfold FinDist.expect at h; linarith
    have hterm : μ.w a * bias (θ a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum a (Finset.mem_univ a)
    have hsq : bias (θ a) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hwa
    have hbias : bias (θ a) = 0 := sq_eq_zero_iff.mp hsq
    unfold bias at hbias; linarith
  · intro hfair
    have hsum : μ.expect (fun a => bias (θ a) ^ 2) = 0 := by
      unfold FinDist.expect
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hwa : μ.w a = 0
      · simp [hwa]
      · simp [bias, hfair a hwa]
    rw [hsum, mul_zero, add_zero]

/-! ### MaxEnt & Pinsker Bridge -/

/-- Binary Shannon entropy in nats (uses Mathlib's convention `Real.log 0 = 0`). -/
noncomputable def binaryEntropy (θ : ℝ) : ℝ :=
  -(θ * Real.log θ + (1 - θ) * Real.log (1 - θ))

/-- KL divergence `D_KL(Bern(θ) || Bern(1/2)) = ln 2 - H(θ)`: the information cost
    (in nats) required to deviate from the zero-information ground state `1/2`. -/
noncomputable def klFromHalf (θ : ℝ) : ℝ :=
  Real.log 2 - binaryEntropy θ

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  unfold binaryEntropy; simp

lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  unfold binaryEntropy; simp

lemma binaryEntropy_half : binaryEntropy (1 / 2) = Real.log 2 := by
  unfold binaryEntropy
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hsub, hlog]; ring

lemma klFromHalf_zero : klFromHalf 0 = Real.log 2 := by
  unfold klFromHalf; rw [binaryEntropy_zero, sub_zero]

lemma klFromHalf_one : klFromHalf 1 = Real.log 2 := by
  unfold klFromHalf; rw [binaryEntropy_one, sub_zero]

lemma klFromHalf_half : klFromHalf (1 / 2) = 0 := by
  unfold klFromHalf; rw [binaryEntropy_half, sub_self]

lemma binaryEntropy_one_sub (θ : ℝ) : binaryEntropy (1 - θ) = binaryEntropy θ := by
  unfold binaryEntropy
  have h : 1 - (1 - θ) = θ := by ring
  rw [h]; ring

lemma klFromHalf_one_sub (θ : ℝ) : klFromHalf (1 - θ) = klFromHalf θ := by
  unfold klFromHalf; rw [binaryEntropy_one_sub]

lemma bias_one_sub (θ : ℝ) : bias (1 - θ) = -bias θ := by
  unfold bias; ring

lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hlog] at h
  linarith

/-- Half-interval core of binary Pinsker: on `[1/2, 1)`, the second derivative of
    `f(t) = D_KL(t || 1/2) - 2(t - 1/2)²` is `(2t - 1)² / (t(1 - t)) ≥ 0`. -/
private lemma binary_pinsker_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    2 * bias θ ^ 2 ≤ klFromHalf θ := by
  let f : ℝ → ℝ := fun t => klFromHalf t - 2 * bias t ^ 2
  let g : ℝ → ℝ := fun t => Real.log t - Real.log (1 - t) - 4 * t + 2
  let g' : ℝ → ℝ := fun t => t⁻¹ + (1 - t)⁻¹ - 4
  have hg_deriv : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1x0 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (0 - 1)) x :=
      (Real.hasDerivAt_log h1x0).comp x hsub
    have h3 : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) x :=
      (hasDerivAt_id x).const_mul 4
    have h4 := ((h1.sub h2).sub h3).add (hasDerivAt_const x (2 : ℝ))
    convert h4 using 1
    dsimp [g']; ring
  have hg'_nonneg : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ g' x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have hx0 : x ≠ 0 := hx_pos.ne'
    have h1x0 : 1 - x ≠ 0 := h1x_pos.ne'
    have h_eq : g' x = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
      dsimp [g']; field_simp [hx0, h1x0]; ring
    rw [h_eq]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hx_pos.le h1x_pos.le)
  have hg_mono : MonotoneOn g (Set.Ico (1 / 2 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2 : ℝ) 1) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x (interior_subset hx)).deriv]
      exact hg'_nonneg x (interior_subset hx)
  have hg_nonneg : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ g x := by
    intro x hx
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hle := hg_mono hhalf_mem hx hx.1
    have hg_half : g (1 / 2) = 0 := by
      dsimp [g]
      have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hsub]; ring
    rwa [hg_half] at hle
  have hf_deriv : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt f (g x) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h1x0 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (0 - 1)) x :=
      (Real.hasDerivAt_log h1x0).comp x hsub
    have h2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t))
        ((0 - 1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (0 - 1))) x :=
      hsub.mul hlog2
    have h_ent : HasDerivAt binaryEntropy
        (-((1 * Real.log x + x * x⁻¹)
          + ((0 - 1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (0 - 1))))) x :=
      (h1.add h2).neg
    have h_kl : HasDerivAt klFromHalf
        (0 - -((1 * Real.log x + x * x⁻¹)
          + ((0 - 1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (0 - 1))))) x :=
      (hasDerivAt_const x (Real.log 2)).sub h_ent
    have h_bias : HasDerivAt bias (1 - 0) x :=
      (hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2 : ℝ))
    have h_sq : HasDerivAt (fun t => 2 * bias t ^ 2)
        (2 * ((2 : ℕ) * bias x ^ (2 - 1) * (1 - 0))) x :=
      (h_bias.pow 2).const_mul 2
    have hf_raw := h_kl.sub h_sq
    convert hf_raw using 1
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    rw [h21, pow_one]
    dsimp [g, bias]
    field_simp [hx0, h1x0]
    ring
  have hf_mono : MonotoneOn f (Set.Ico (1 / 2 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2 : ℝ) 1) ?_ ?_ ?_
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf_deriv x (interior_subset hx)).deriv]
      exact hg_nonneg x (interior_subset hx)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hle := hf_mono hhalf_mem hθ hθ.1
  have hf_half : f (1 / 2) = 0 := by
    dsimp [f]; rw [klFromHalf_half]; unfold bias; ring
  dsimp [f] at hle
  linarith

/-- Binary Pinsker's inequality on `[0, 1]`: deviating from `1/2` by `Δ = θ - 1/2`
    strictly costs at least `2 Δ²` nats of information. -/
theorem binary_pinsker {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    2 * bias θ ^ 2 ≤ klFromHalf θ := by
  rcases eq_or_lt_of_le hθ.1 with rfl | h0
  · rw [klFromHalf_zero]; unfold bias; ring_nf; linarith [one_half_le_log_two]
  rcases eq_or_lt_of_le hθ.2 with rfl | h1
  · rw [klFromHalf_one]; unfold bias; ring_nf; linarith [one_half_le_log_two]
  by_cases hhalf : (1 / 2 : ℝ) ≤ θ
  · exact binary_pinsker_Ico ⟨hhalf, h1⟩
  · have hsym : 1 - θ ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h := binary_pinsker_Ico hsym
    rw [klFromHalf_one_sub, bias_one_sub, neg_sq] at h
    exact h

/-- MaxEnt upper bound: binary entropy never exceeds `ln 2`. -/
theorem binaryEntropy_le_log_two {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropy θ ≤ Real.log 2 := by
  have hp := binary_pinsker hθ
  have hsq : 0 ≤ 2 * bias θ ^ 2 := by positivity
  unfold klFromHalf at hp
  linarith

/-- MaxEnt uniqueness: `θ = 1/2` is the unique zero-information / maximum-entropy point. -/
theorem binaryEntropy_eq_log_two_iff {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropy θ = Real.log 2 ↔ θ = 1 / 2 := by
  constructor
  · intro h
    have hp := binary_pinsker hθ
    unfold klFromHalf at hp
    have hsq : bias θ ^ 2 = 0 := by nlinarith [sq_nonneg (bias θ)]
    have hbias : bias θ = 0 := sq_eq_zero_iff.mp hsq
    unfold bias at hbias; linarith
  · rintro rfl
    exact binaryEntropy_half

theorem klFromHalf_nonneg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ klFromHalf θ :=
  le_trans (by positivity) (binary_pinsker hθ)

theorem klFromHalf_eq_zero_iff {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    klFromHalf θ = 0 ↔ θ = 1 / 2 := by
  unfold klFromHalf
  rw [sub_eq_zero, eq_comm]
  exact binaryEntropy_eq_log_two_iff hθ

/-- Ensemble identity: average KL cost equals `ln 2 - E_μ[H(θ)]`.
    When the ensemble is polarity-balanced (`E[θ] = 1/2`), this is literally the
    mutual information `I(X; S) = H(X) - H(X | S)` hidden inside the proposition's identity. -/
theorem expect_klFromHalf_eq_log_two_sub_expect_entropy
    {α : Type*} [Fintype α] (μ : FinDist α) (θ : α → ℝ) :
    μ.expect (fun a => klFromHalf (θ a))
      = Real.log 2 - μ.expect (fun a => binaryEntropy (θ a)) := by
  unfold FinDist.expect klFromHalf
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- Ensemble Pinsker / Two-Flip Information Bridge: the excess agreement on a second flip
    is bounded above by the average information needed to specify the propositions. -/
theorem twoFlipAgree_sub_half_le_expect_kl
    {α : Type*} [Fintype α] (μ : FinDist α) (θ : α → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) :
    μ.expect (fun a => twoFlipAgree (θ a)) - 1 / 2
      ≤ μ.expect (fun a => klFromHalf (θ a)) := by
  rw [expect_twoFlipAgree]
  have h_lhs : 1 / 2 + 2 * μ.expect (fun a => bias (θ a) ^ 2) - 1 / 2
      = ∑ a, μ.w a * (2 * bias (θ a) ^ 2) := by
    unfold FinDist.expect
    rw [add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h_lhs]
  unfold FinDist.expect
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (binary_pinsker (hθ a)) (μ.nonneg a)

/-- Unified epistemic equivalence: maximum ensemble entropy, zero information cost,
    two-flip neutrality, and pointwise fairness (`θ = 1/2`) are all logically equivalent. -/
theorem expect_klFromHalf_eq_zero_iff_all_fair
    {α : Type*} [Fintype α] (μ : FinDist α) (θ : α → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) :
    μ.expect (fun a => klFromHalf (θ a)) = 0
      ↔ ∀ a, μ.w a ≠ 0 → θ a = 1 / 2 := by
  have hnonneg : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ μ.w a * klFromHalf (θ a) :=
    fun a _ => mul_nonneg (μ.nonneg a) (klFromHalf_nonneg (hθ a))
  constructor
  · intro h a hwa
    have hterm : μ.w a * klFromHalf (θ a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h a (Finset.mem_univ a)
    have hkl : klFromHalf (θ a) = 0 := (mul_eq_zero.mp hterm).resolve_left hwa
    exact (klFromHalf_eq_zero_iff (hθ a)).mp hkl
  · intro hfair
    unfold FinDist.expect
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hwa : μ.w a = 0
    · simp [hwa]
    · dsimp only
      rw [hfair a hwa, klFromHalf_half, mul_zero]

theorem maxEnt_iff_twoFlip_neutral
    {α : Type*} [Fintype α] (μ : FinDist α) (θ : α → ℝ)
    (hθ : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1) :
    μ.expect (fun a => binaryEntropy (θ a)) = Real.log 2
      ↔ μ.expect (fun a => twoFlipAgree (θ a)) = 1 / 2 := by
  have h1 : μ.expect (fun a => binaryEntropy (θ a)) = Real.log 2
      ↔ μ.expect (fun a => klFromHalf (θ a)) = 0 := by
    rw [expect_klFromHalf_eq_log_two_sub_expect_entropy, sub_eq_zero, eq_comm]
  rw [h1, expect_klFromHalf_eq_zero_iff_all_fair μ θ hθ, ← twoFlipAgree_eq_half_iff_all_fair]

/-! ### Bridge to `LogicalProbability`: The 16 Truth-Functions Independent of `p₁` -/

section TractarianBridge

open LogicalProbability

/-- Conditional truth probability `P(truthFunc2 c | p₁)` as a real number in `[0, 1]`. -/
noncomputable def theta16 (c : Fin 16) : ℝ :=
  (truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ) / (truthGrounds p₁ : ℝ)

/-- Uniform distribution over all 16 truth-functions of `(p₂, p₃)`. -/
def uniform16 : FinDist (Fin 16) where
  w := fun _ => 1 / 16
  nonneg := fun _ => by norm_num
  sum_eq_one := by simp

/-- Deterministic choice strategy picking polarity `+1`. -/
def detPlus : FinDist Unit where
  w := fun _ => 1
  nonneg := fun _ => by norm_num
  sum_eq_one := by simp

/-- Bitwise complement on 4-bit truth-table codes corresponds to logical negation `¬ₗ`. -/
def negCode (c : Fin 16) : Fin 16 := ⟨15 - c.val, by omega⟩

lemma negCode_involutive : Function.Involutive negCode := by
  intro c
  apply Fin.ext
  show 15 - (15 - c.val) = c.val
  omega

private lemma truthGrounds_p1 : truthGrounds p₁ = 4 := by decide

private lemma truthGrounds_negCode (c : Fin 16) :
    truthGrounds (truthFunc2 (negCode c) ∧ₗ p₁) + truthGrounds (truthFunc2 c ∧ₗ p₁) = 4 := by
  fin_cases c <;> decide

lemma theta16_negCode (c : Fin 16) : theta16 (negCode c) = 1 - theta16 c := by
  unfold theta16
  have hadd := truthGrounds_negCode c
  have hp1 := truthGrounds_p1
  have hcast : (truthGrounds (truthFunc2 (negCode c) ∧ₗ p₁) : ℝ)
      + (truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ) = 4 := by
    exact_mod_cast hadd
  rw [hp1]
  push_cast
  linarith

lemma theta16_mem_Icc (c : Fin 16) : theta16 c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold theta16
  have hp1 := truthGrounds_p1
  have hle : truthGrounds (truthFunc2 c ∧ₗ p₁) ≤ 4 := by
    have := truthGrounds_negCode c; omega
  have hle' : (truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ) ≤ 4 := by exact_mod_cast hle
  rw [hp1]
  push_cast
  constructor
  · positivity
  · linarith

/--
Concrete witness tying all three pillars together on the 16 truth-functions independent of `p₁`:
1. Single-draw match probability is **exactly `1 / 2`** (even under deterministic `+1` choice),
   via `tractatus_5152_strengthened`.
2. Two-flip agreement is **strictly greater than `1 / 2`** — specifically `5 / 8` —
   so `1 / 8` of excess agreement leaks out on a second draw.
3. By Ensemble Pinsker (`twoFlipAgree_sub_half_le_expect_kl`), the average information cost
   `E_μ[D_KL(θ || 1/2)]` is at least `1 / 8` nats, strictly bounded away from `0`.
-/
theorem all16_single_half_twoFlip_and_pinsker :
    (∑ p : Fin 16 × Unit,
      (uniform16.w p.1 * detPlus.w p.2) * matchProb (1 : ℝ) (theta16 p.1)) = 1 / 2 ∧
    uniform16.expect (fun c => twoFlipAgree (theta16 c)) = 5 / 8 ∧
    (1 / 8 : ℝ) ≤ uniform16.expect (fun c => klFromHalf (theta16 c)) := by
  have h1 : (∑ p : Fin 16 × Unit,
      (uniform16.w p.1 * detPlus.w p.2) * matchProb (1 : ℝ) (theta16 p.1)) = 1 / 2 :=
    tractatus_5152_strengthened uniform16 detPlus theta16 (fun _ => 1)
      negCode negCode_involutive (fun _ => rfl) theta16_negCode
  have h2 : uniform16.expect (fun c => twoFlipAgree (theta16 c)) = 5 / 8 := by
    have hnat : (∑ c : Fin 16,
        (truthGrounds (truthFunc2 c ∧ₗ p₁) ^ 2 +
          (4 - truthGrounds (truthFunc2 c ∧ₗ p₁)) ^ 2)) = 160 := by decide
    have hreal : (∑ c : Fin 16,
        ((truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ) ^ 2 +
          (4 - (truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ)) ^ 2)) = 160 := by
      have hcast : (∑ c : Fin 16,
          ((truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ) ^ 2 +
            ((4 - truthGrounds (truthFunc2 c ∧ₗ p₁) : ℕ) : ℝ) ^ 2)) = 160 := by
        exact_mod_cast hnat
      rw [← hcast]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hle : truthGrounds (truthFunc2 c ∧ₗ p₁) ≤ 4 := by
        have := truthGrounds_negCode c; omega
      rw [Nat.cast_sub hle]
      norm_num
    have hpt : ∀ c : Fin 16,
        uniform16.w c * twoFlipAgree (theta16 c) =
          (1 / 256 : ℝ) *
            ((truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ) ^ 2 +
              (4 - (truthGrounds (truthFunc2 c ∧ₗ p₁) : ℝ)) ^ 2) := by
      intro c
      unfold uniform16 twoFlipAgree theta16
      rw [truthGrounds_p1]
      push_cast
      ring
    unfold FinDist.expect
    simp_rw [hpt]
    rw [← Finset.mul_sum, hreal]
    norm_num
  have h3 : (1 / 8 : ℝ) ≤ uniform16.expect (fun c => klFromHalf (theta16 c)) := by
    have hp := twoFlipAgree_sub_half_le_expect_kl uniform16 theta16 theta16_mem_Icc
    linarith
  exact ⟨h1, h2, h3⟩

/-- Concrete information-cost lower bounds for the three canonical truth-table slots:
    - Elementary `p₂`: `θ = 1/2`, `D_KL = 0`, `2Δ² = 0`
    - Conjunction `p₂ ∧ p₃`: `θ = 1/4`, `2Δ² = 1/8 = 0.125 ≤ D_KL(1/4 || 1/2)`
    - Tautology / Contradiction: `θ ∈ {1, 0}`, `2Δ² = 1/2 = 0.5 ≤ ln 2 = D_KL` -/
theorem canonical_slot_information_costs :
    (klFromHalf (1 / 2) = 0 ∧ 2 * bias (1 / 2) ^ 2 = 0) ∧
    (2 * bias (1 / 4) ^ 2 = 1 / 8 ∧ (1 / 8 : ℝ) ≤ klFromHalf (1 / 4)) ∧
    (2 * bias 1 ^ 2 = 1 / 2 ∧ klFromHalf 1 = Real.log 2 ∧ (1 / 2 : ℝ) ≤ klFromHalf 1) ∧
    (2 * bias 0 ^ 2 = 1 / 2 ∧ klFromHalf 0 = Real.log 2 ∧ (1 / 2 : ℝ) ≤ klFromHalf 0) := by
  have h14 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp14 := binary_pinsker h14
  have hb14 : 2 * bias (1 / 4) ^ 2 = 1 / 8 := by unfold bias; norm_num
  refine ⟨⟨klFromHalf_half, by unfold bias; norm_num⟩,
          ⟨hb14, by linarith⟩,
          ⟨by unfold bias; norm_num, klFromHalf_one, by rw [klFromHalf_one]; exact one_half_le_log_two⟩,
          ⟨by unfold bias; norm_num, klFromHalf_zero, by rw [klFromHalf_zero]; exact one_half_le_log_two⟩⟩

end TractarianBridge

end

end Tractatus5152
