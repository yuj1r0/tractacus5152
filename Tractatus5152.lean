import LogicalProbability

/-!
# Clean Factorization & Two-Flip Sharpness Boundary (`Tractatus5152`)

A zero-dependency Lean 4.16.0 compilation of the `Tractatus5152` framework
over the exact ordered field `Q` (matching every definition and theorem of
the Mathlib formulation, with zero external downloads and zero `sorry`s):

- `FinDist α`, `FinDist.expect`
- `bias θ := θ - 1 / 2`, `matchProb c θ := 1 / 2 + c * bias θ`
- `match_prob_factorization`:
    `E_{μ × ν}[matchProb c θ] = 1 / 2 + E_ν[c] * E_μ[bias θ]`
- `match_prob_eq_half_iff`:
    `E_{μ × ν}[matchProb c θ] = 1 / 2 ↔ E_ν[c] = 0 ∨ E_μ[bias θ] = 0`
- `expect_bias_eq_zero_of_involution`:
    any weight-preserving involution `σ` complementing `θ` forces `E_μ[bias θ] = 0`
    (no fixed-point-freeness required!)
- `tractatus_5152_strengthened`:
    holds for arbitrary biased / compound propositions and ANY independent choice
    strategy `ν` (even deterministically picking `+1`)
- `twoFlipAgree θ := θ ^ 2 + (1 - θ) ^ 2 = 1 / 2 + 2 * bias θ ^ 2`
- `expect_twoFlipAgree`, `twoFlipAgree_ge_half`, `twoFlipAgree_eq_half_iff_all_fair`:
    two-flip agreement hits `1 / 2` iff every proposition in the support of `μ`
    is genuinely unbiased (`θ a = 1 / 2`)
- **Bridge to `LogicalProbability`**:
    concrete instantiation on all 16 truth-functions of `(p₂, p₃)` independent of `p₁`,
    showing single-draw match probability `= 1 / 2` while two-flip agreement `= 5 / 8 > 1 / 2`.
-/

namespace Tractatus5152

open LogicalProbability

/-- A finite type with a complete, duplicate-free enumeration (zero-dependency `Fintype`). -/
class FinEnum (α : Type _) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ a : α, a ∈ elems

private def finElems : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finElems n).map Fin.succ

private theorem finElems_nodup : ∀ n : Nat, (finElems n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => by
      simp only [finElems]
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))) (finElems_nodup n)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨k, _, hk⟩
      have h0 : k.val + 1 = 0 := congrArg Fin.val hk
      omega

private theorem finElems_complete : ∀ {n : Nat} (i : Fin n), i ∈ finElems n
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self _ _
  | _ + 1, ⟨k + 1, hk⟩ =>
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, finElems_complete _, rfl⟩)

instance (n : Nat) : FinEnum (Fin n) where
  elems := finElems n
  nodup := finElems_nodup n
  complete := finElems_complete

instance : FinEnum Unit where
  elems := [()]
  nodup := List.pairwise_singleton _ _
  complete := fun () => List.mem_cons_self _ _

instance : FinEnum Bool where
  elems := [false, true]
  nodup := by decide
  complete := fun b => by cases b <;> decide

/-- Product enumeration `α × γ` (row-major `flatMap`). -/
def prodElems {α γ : Type _} (la : List α) (lg : List γ) : List (α × γ) :=
  la.flatMap fun a => lg.map fun g => (a, g)

instance {α γ : Type _} [FinEnum α] [FinEnum γ] : FinEnum (α × γ) where
  elems := prodElems (FinEnum.elems (α := α)) (FinEnum.elems (α := γ))
  nodup := by
    have aux : ∀ {la : List α} {lg : List γ},
        la.Nodup → lg.Nodup → (prodElems la lg).Nodup := by
      intro la lg hla hlg
      induction la with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
          have ha_not : a ∉ as := (List.nodup_cons.mp hla).1
          have has_nd : as.Nodup := (List.nodup_cons.mp hla).2
          unfold prodElems
          rw [List.flatMap_cons]
          have hrow : (lg.map fun g => (a, g)).Nodup :=
            nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) hlg
          refine List.pairwise_append.mpr ⟨hrow, ih has_nd, ?_⟩
          intro p₁ hp₁ p₂ hp₂ heq
          rcases List.mem_map.mp hp₁ with ⟨g₁, _, rfl⟩
          rcases List.mem_flatMap.mp hp₂ with ⟨a₂, ha₂, hg₂⟩
          rcases List.mem_map.mp hg₂ with ⟨g₂, _, rfl⟩
          have haeq : a = a₂ := (Prod.mk.inj heq).1
          exact ha_not (haeq ▸ ha₂)
    exact aux FinEnum.nodup FinEnum.nodup
  complete := by
    rintro ⟨a, g⟩
    unfold prodElems
    exact List.mem_flatMap.mpr
      ⟨a, FinEnum.complete a, List.mem_map.mpr ⟨g, FinEnum.complete g, rfl⟩⟩

/-- Sum over all elements of a finite type `α`. -/
def finSum {α : Type _} [FinEnum α] (f : α → Q) : Q :=
  sumQ f FinEnum.elems

theorem finSum_prod {α γ : Type _} [FinEnum α] [FinEnum γ] (f : α × γ → Q) :
    finSum f = finSum fun a : α => finSum fun g : γ => f (a, g) := by
  unfold finSum
  change sumQ f (prodElems FinEnum.elems FinEnum.elems) = _
  unfold prodElems
  rw [sumQ_flatMap]
  apply sumQ_congr
  intro a _
  rw [sumQ_map]

/-- A finite probability distribution over `α`. -/
structure FinDist (α : Type _) [FinEnum α] where
  w : α → Q
  nonneg : ∀ a, (0 : Q) ≤ w a
  sum_eq_one : finSum w = 1

/-- Expectation of a rational-valued observable under a finite distribution. -/
def FinDist.expect {α : Type _} [FinEnum α] (μ : FinDist α) (f : α → Q) : Q :=
  finSum fun a => μ.w a * f a

/-- Signed bias of a proposition/coin with truth probability `θ`: `Δ = θ - 1/2`. -/
def bias (θ : Q) : Q := θ - 1 / 2

/-- Probability that an outcome with bias `θ - 1/2` matches chosen polarity `c ∈ {-1, +1}`. -/
def matchProb (c θ : Q) : Q := 1 / 2 + c * bias θ

theorem matchProb_pos (θ : Q) : matchProb 1 θ = θ := by
  unfold matchProb bias
  rw [Q.one_mul, Q.add_comm, Q.sub_add_cancel]

theorem matchProb_neg (θ : Q) : matchProb (-1) θ = 1 - θ := by
  unfold matchProb bias
  rw [Q.neg_one_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
      Q.add_comm (-θ) (1 / 2 : Q), ← Q.add_assoc,
      show (1 / 2 : Q) + 1 / 2 = 1 by rw [← Q.half_eq_one_div_two]; exact Q.half_add_half]

/-- Master factorization: under an independent product distribution `μ × ν`,
    the overall match probability is `1/2 + E_ν[c] * E_μ[bias θ]`. -/
theorem match_prob_factorization
    {α γ : Type _} [FinEnum α] [FinEnum γ]
    (μ : FinDist α) (ν : FinDist γ)
    (θ : α → Q) (c : γ → Q) :
    finSum (fun p : α × γ => (μ.w p.1 * ν.w p.2) * matchProb (c p.2) (θ p.1))
      = 1 / 2 + ν.expect c * μ.expect (fun a => bias (θ a)) := by
  rw [finSum_prod]
  have h1 : ∀ a : α,
      finSum (fun g : γ => (μ.w a * ν.w g) * matchProb (c g) (θ a))
      = (1 / 2) * μ.w a * finSum ν.w
        + (μ.w a * bias (θ a)) * finSum (fun g : γ => ν.w g * c g) := by
    intro a
    unfold finSum matchProb
    have hpt : ∀ g : γ,
        (μ.w a * ν.w g) * (1 / 2 + c g * bias (θ a))
        = (1 / 2) * μ.w a * ν.w g + (μ.w a * bias (θ a)) * (ν.w g * c g) := by
      intro g
      rw [Q.left_distrib]
      congr 1
      · rw [Q.mul_comm (μ.w a * ν.w g) (1 / 2), ← Q.mul_assoc]
      · calc
          (μ.w a * ν.w g) * (c g * bias (θ a))
            = μ.w a * (ν.w g * (c g * bias (θ a))) := Q.mul_assoc _ _ _
          _ = μ.w a * ((ν.w g * c g) * bias (θ a)) := by rw [Q.mul_assoc]
          _ = μ.w a * (bias (θ a) * (ν.w g * c g)) := by rw [Q.mul_comm (ν.w g * c g)]
          _ = (μ.w a * bias (θ a)) * (ν.w g * c g) := (Q.mul_assoc _ _ _).symm
    rw [sumQ_congr (fun g _ => hpt g), sumQ_add, sumQ_mul_left, sumQ_mul_left]
  unfold finSum FinDist.expect
  have h1' : ∀ a ∈ (FinEnum.elems (α := α)),
      sumQ (fun g => (μ.w a * ν.w g) * matchProb (c g) (θ a)) FinEnum.elems
      = (1 / 2) * μ.w a + (μ.w a * bias (θ a)) * sumQ (fun g => ν.w g * c g) FinEnum.elems := by
    intro a _
    have := h1 a
    unfold finSum at this
    have hν : sumQ ν.w FinEnum.elems = 1 := ν.sum_eq_one
    rw [this, hν, Q.mul_one]
  rw [sumQ_congr h1', sumQ_add, sumQ_mul_left, sumQ_mul_right]
  have hμ : sumQ μ.w FinEnum.elems = 1 := μ.sum_eq_one
  rw [hμ, Q.mul_one, Q.mul_comm (sumQ (fun a => μ.w a * bias (θ a)) FinEnum.elems)]
  rfl

/-- Exact characterization: match probability equals `1/2` iff either the choice is
    polarity-blind (`E[c] = 0`) OR the ensemble is bias-balanced (`E[bias θ] = 0`). -/
theorem match_prob_eq_half_iff
    {α γ : Type _} [FinEnum α] [FinEnum γ]
    (μ : FinDist α) (ν : FinDist γ)
    (θ : α → Q) (c : γ → Q) :
    finSum (fun p : α × γ => (μ.w p.1 * ν.w p.2) * matchProb (c p.2) (θ p.1)) = 1 / 2
      ↔ ν.expect c = 0 ∨ μ.expect (fun a => bias (θ a)) = 0 := by
  rw [match_prob_factorization]
  constructor
  · intro h
    have hmul : ν.expect c * μ.expect (fun a => bias (θ a)) = 0 := by
      have h' : (1 / 2 : Q) + ν.expect c * μ.expect (fun a => bias (θ a)) = (1 / 2 : Q) + 0 := by
        rw [Q.add_zero]
        exact h
      exact Q.add_left_cancel h'
    exact Q.mul_eq_zero.mp hmul
  · rintro (hc | hθ)
    · rw [hc, Q.zero_mul, Q.add_zero]
    · rw [hθ, Q.mul_zero, Q.add_zero]

/-- Uphill/downhill involution lemma: any weight-preserving involution `σ` that
    complements truth probabilities forces `E_μ[bias θ] = 0`.
    Note: `σ` does not even need to be fixed-point-free. -/
theorem expect_bias_eq_zero_of_involution
    {α : Type _} [FinEnum α]
    (μ : FinDist α) (θ : α → Q)
    (σ : α → α) (hσ : ∀ a, σ (σ a) = a)
    (hw : ∀ a, μ.w (σ a) = μ.w a)
    (hθ : ∀ a, θ (σ a) = 1 - θ a) :
    μ.expect (fun a => bias (θ a)) = 0 := by
  have hneg : ∀ a, μ.w (σ a) * bias (θ (σ a)) = -(μ.w a * bias (θ a)) := by
    intro a
    rw [hw a, hθ a]
    have hbias_neg : bias (1 - θ a) = -(bias (θ a)) := by
      unfold bias
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
      rw [Q.add_assoc, Q.add_comm (-(θ a)), ← Q.add_assoc]
      have h12 : (1 : Q) + -(1 / 2 : Q) = 1 / 2 := Q.one_sub_half
      rw [h12, Q.add_comm]
    rw [hbias_neg, Q.mul_neg]
  have hperm : (FinEnum.elems.map σ).Perm (FinEnum.elems (α := α)) :=
    perm_map_involution FinEnum.nodup hσ (fun a _ => FinEnum.complete (σ a))
  have hsum : μ.expect (fun a => bias (θ a)) = -μ.expect (fun a => bias (θ a)) := by
    unfold FinDist.expect finSum
    calc
      sumQ (fun a => μ.w a * bias (θ a)) FinEnum.elems
        = sumQ (fun a => μ.w a * bias (θ a)) (FinEnum.elems.map σ) :=
            (sumQ_perm _ hperm).symm
      _ = sumQ (fun a => μ.w (σ a) * bias (θ (σ a))) FinEnum.elems :=
            sumQ_map _ σ FinEnum.elems
      _ = sumQ (fun a => -(μ.w a * bias (θ a))) FinEnum.elems :=
            sumQ_congr fun a _ => hneg a
      _ = -(sumQ (fun a => μ.w a * bias (θ a)) FinEnum.elems) :=
            sumQ_neg _ FinEnum.elems
  exact Q.eq_zero_of_eq_neg hsum

/-- Strengthened *Tractatus* 5.152: works for arbitrary biased / compound propositions
    and ANY independent choice strategy `ν` (even deterministically picking `+1`). -/
theorem tractatus_5_152_strengthened
    {α γ : Type _} [FinEnum α] [FinEnum γ]
    (μ : FinDist α) (ν : FinDist γ)
    (θ : α → Q) (c : γ → Q)
    (σ : α → α) (hσ : ∀ a, σ (σ a) = a)
    (hw : ∀ a, μ.w (σ a) = μ.w a)
    (hθ : ∀ a, θ (σ a) = 1 - θ a) :
    finSum (fun p : α × γ => (μ.w p.1 * ν.w p.2) * matchProb (c p.2) (θ p.1)) = 1 / 2 := by
  rw [match_prob_eq_half_iff]
  right
  exact expect_bias_eq_zero_of_involution μ θ σ hσ hw hθ

/-- Probability that two i.i.d. draws from the same coin/proposition agree. -/
def twoFlipAgree (θ : Q) : Q := θ ^ 2 + (1 - θ) ^ 2

private theorem add_add_add_comm (w x y z : Q) :
    (w + x) + (y + z) = (w + y) + (x + z) := by
  rw [Q.add_assoc, ← Q.add_assoc x y z, Q.add_comm x y, Q.add_assoc y x z, ← Q.add_assoc]

private theorem add_sq_add_sub_sq (a b : Q) :
    (a + b) ^ 2 + (a - b) ^ 2 = (2 : Q) * a ^ 2 + (2 : Q) * b ^ 2 := by
  have h2 : (2 : Q) = 1 + 1 := by apply Quotient.sound; rfl
  have hplus : (a + b) ^ 2 = (a ^ 2 + b ^ 2) + (a * b + a * b) := by
    rw [Q.sq_eq, Q.sq_eq, Q.sq_eq, Q.left_distrib, Q.right_distrib, Q.right_distrib,
        Q.mul_comm b a, add_add_add_comm (a * a) (a * b) (a * b) (b * b),
        Q.add_comm (a * b) (b * b), add_add_add_comm]
  have hminus : (a - b) ^ 2 = (a ^ 2 + b ^ 2) + (-(a * b) + -(a * b)) := by
    rw [Q.sub_eq_add_neg, Q.sq_eq, Q.sq_eq, Q.sq_eq, Q.left_distrib, Q.right_distrib,
        Q.right_distrib, Q.mul_neg, Q.neg_mul, Q.mul_neg, Q.neg_mul, Q.neg_neg,
        Q.mul_comm b a, add_add_add_comm (a * a) (-(a * b)) (-(a * b)) (b * b),
        Q.add_comm (-(a * b)) (b * b), add_add_add_comm]
  have hcancel : (a * b + a * b) + (-(a * b) + -(a * b)) = 0 := by
    rw [add_add_add_comm, Q.add_neg_self, Q.add_zero]
  have h2a : (2 : Q) * a ^ 2 = a ^ 2 + a ^ 2 := by rw [h2, Q.right_distrib, Q.one_mul]
  have h2b : (2 : Q) * b ^ 2 = b ^ 2 + b ^ 2 := by rw [h2, Q.right_distrib, Q.one_mul]
  rw [hplus, hminus, add_add_add_comm, hcancel, Q.add_zero,
      add_add_add_comm, ← h2a, ← h2b]

theorem twoFlipAgree_eq (θ : Q) : twoFlipAgree θ = 1 / 2 + 2 * bias θ ^ 2 := by
  unfold twoFlipAgree
  have hθ : θ = 1 / 2 + bias θ := by
    unfold bias
    rw [Q.add_comm, Q.sub_add_cancel]
  have h1θ : 1 - θ = 1 / 2 - bias θ := by
    unfold bias
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
        Q.add_comm (-θ) (1 / 2 : Q), ← Q.add_assoc,
        show (1 / 2 : Q) + 1 / 2 = 1 by rw [← Q.half_eq_one_div_two]; exact Q.half_add_half]
  have hhalf_sq : (2 : Q) * (1 / 2 : Q) ^ 2 = 1 / 2 := by
    apply Quotient.sound; rfl
  have hstep : θ ^ 2 + (1 - θ) ^ 2 = (1 / 2 + bias θ) ^ 2 + (1 / 2 - bias θ) ^ 2 := by
    rw [h1θ]
    exact congrArg (fun x => x ^ 2 + (1 / 2 - bias θ) ^ 2) hθ
  rw [hstep, add_sq_add_sub_sq, hhalf_sq]

/-- Two-flip expectation exposes the mean squared bias `2 * E[Δ²]`. -/
theorem expect_twoFlipAgree
    {α : Type _} [FinEnum α] (μ : FinDist α) (θ : α → Q) :
    μ.expect (fun a => twoFlipAgree (θ a))
      = 1 / 2 + 2 * μ.expect (fun a => bias (θ a) ^ 2) := by
  unfold FinDist.expect finSum
  have h : ∀ a ∈ (FinEnum.elems (α := α)),
      μ.w a * twoFlipAgree (θ a)
      = (1 / 2) * μ.w a + 2 * (μ.w a * bias (θ a) ^ 2) := by
    intro a _
    rw [twoFlipAgree_eq, Q.left_distrib, Q.mul_comm (μ.w a) (1 / 2),
        ← Q.mul_assoc, Q.mul_comm (μ.w a) 2, Q.mul_assoc]
  rw [sumQ_congr h, sumQ_add, sumQ_mul_left, sumQ_mul_left]
  have hμ : sumQ μ.w FinEnum.elems = 1 := μ.sum_eq_one
  rw [hμ, Q.mul_one]

theorem twoFlipAgree_ge_half
    {α : Type _} [FinEnum α] (μ : FinDist α) (θ : α → Q) :
    1 / 2 ≤ μ.expect (fun a => twoFlipAgree (θ a)) := by
  rw [expect_twoFlipAgree]
  have h : (0 : Q) ≤ μ.expect (fun a => bias (θ a) ^ 2) := by
    unfold FinDist.expect finSum
    exact sumQ_nonneg fun a _ => Q.mul_nonneg (μ.nonneg a) (Q.sq_nonneg _)
  have h2 : (0 : Q) ≤ (2 : Q) * μ.expect (fun a => bias (θ a) ^ 2) :=
    Q.mul_nonneg (by rw [show (2 : Q) = Quotient.mk PreQ.setoid ⟨2, 1, Nat.zero_lt_one⟩ from rfl,
                         Q.nonneg_mk_iff]; decide) h
  exact Q.le_add_of_nonneg_right h2

/-- Sharpness boundary: two-flip agreement is `1/2` iff every proposition in the
    support of `μ` is genuinely unbiased (`θ a = 1/2`). -/
theorem twoFlipAgree_eq_half_iff_all_fair
    {α : Type _} [FinEnum α] (μ : FinDist α) (θ : α → Q) :
    μ.expect (fun a => twoFlipAgree (θ a)) = 1 / 2
      ↔ ∀ a, μ.w a ≠ 0 → θ a = 1 / 2 := by
  rw [expect_twoFlipAgree]
  have hnonneg : ∀ a ∈ (FinEnum.elems (α := α)), (0 : Q) ≤ μ.w a * bias (θ a) ^ 2 :=
    fun a _ => Q.mul_nonneg (μ.nonneg a) (Q.sq_nonneg _)
  constructor
  · intro h a hwa
    have hmul : (2 : Q) * μ.expect (fun b => bias (θ b) ^ 2) = 0 := by
      have h' : (1 / 2 : Q) + 2 * μ.expect (fun b => bias (θ b) ^ 2) = (1 / 2 : Q) + 0 := by
        rw [Q.add_zero]; exact h
      exact Q.add_left_cancel h'
    have hsum : sumQ (fun b => μ.w b * bias (θ b) ^ 2) FinEnum.elems = 0 :=
      (Q.mul_eq_zero.mp hmul).resolve_left (Q.ofNat_ne_zero (n := 2) (by omega))
    have hterm : μ.w a * bias (θ a) ^ 2 = 0 :=
      (sumQ_eq_zero_iff_of_nonneg hnonneg).mp hsum a (FinEnum.complete a)
    have hsq : bias (θ a) ^ 2 = 0 := (Q.mul_eq_zero.mp hterm).resolve_left hwa
    have hbias : bias (θ a) = 0 := Q.sq_eq_zero_iff.mp hsq
    exact Q.sub_eq_zero.mp hbias
  · intro hfair
    have hsum : μ.expect (fun a => bias (θ a) ^ 2) = 0 := by
      unfold FinDist.expect finSum
      rw [sumQ_eq_zero_iff_of_nonneg hnonneg]
      intro a _
      by_cases hwa : μ.w a = 0
      · rw [hwa, Q.zero_mul]
      · rw [bias, hfair a hwa, Q.sub_self, Q.sq_eq, Q.zero_mul, Q.mul_zero]
    rw [hsum, Q.mul_zero, Q.add_zero]

/-! ## Bridge to `LogicalProbability`: The 16 Truth-Functions Independent of `p₁` -/

/-- Uniform distribution over the 16 truth-functions of `(p₂, p₃)` (all independent of `p₁`). -/
def uniform16 : FinDist (Fin 16) where
  w := fun _ => (1 : Q) / 16
  nonneg := fun _ => by
    change (0 : Q) ≤ Quotient.mk PreQ.setoid _
    rw [Q.nonneg_mk_iff]
    decide
  sum_eq_one := by decide

/-- Deterministic choice strategy picking polarity `+1` (no randomization needed!). -/
def detPlus : FinDist Unit where
  w := fun _ => 1
  nonneg := fun _ => by
    change (0 : Q) ≤ Quotient.mk PreQ.setoid ⟨1, 1, Nat.zero_lt_one⟩
    rw [Q.nonneg_mk_iff]
    decide
  sum_eq_one := by decide

/-- Bitwise complement on 4-bit truth-table codes corresponds to logical negation `¬ₗ`. -/
def negCode (c : Fin 16) : Fin 16 := ⟨15 - c.val, by omega⟩

theorem negCode_involutive (c : Fin 16) : negCode (negCode c) = c := by
  apply Fin.ext
  show 15 - (15 - c.val) = c.val
  omega

/--
Concrete witness tying `Tractatus5152` directly to `LogicalProbability`:
For the 16 truth-functions `θ c = P(truthFunc2 c | p₁)` independent of `p₁`:
1. Single-draw match probability is **exactly `1 / 2`** (even under deterministic `+1` choice!),
   via `tractatus_5_152_strengthened` with the negation involution `negCode`.
2. Two-flip agreement is **strictly greater than `1 / 2`** — specifically `5 / 8` —
   witnessing the sharpness boundary (`twoFlipAgree_eq_half_iff_all_fair`), because
   asymmetric compounds like `p₂ ∧ p₃` have `P = 1/4 ≠ 1/2`.
-/
theorem all16_single_half_but_twoFlip_five_eighths :
    finSum (fun p : Fin 16 × Unit =>
      (uniform16.w p.1 * detPlus.w p.2) *
        matchProb (1 : Q) (P(truthFunc2 p.1 | p₁))) = 1 / 2 ∧
    uniform16.expect (fun c => twoFlipAgree (P(truthFunc2 c | p₁))) = (5 : Q) / 8 ∧
    uniform16.expect (fun c => twoFlipAgree (P(truthFunc2 c | p₁))) ≠ 1 / 2 := by
  refine ⟨?_, by decide, by decide⟩
  exact tractatus_5_152_strengthened uniform16 detPlus
    (fun c => P(truthFunc2 c | p₁)) (fun _ => 1)
    negCode negCode_involutive (fun _ => rfl) (by decide)

end Tractatus5152
