/-!
# Wittgenstein's Logical Probability (*Tractatus Logico-Philosophicus* 5.15–5.152)

A completely self-contained Lean 4 formalization (zero external dependencies,
zero `sorry`s, zero custom axioms) of the theorems and counterexample in
`logical_probability.pdf`:

1. **Exact Rational Arithmetic (`Q`)** with decimal literal `0.5 = 1 / 2`.
2. **Tractarian Possible Worlds & Conditional Logical Probability**:
   - Product space `World n := Fin n → Bool` of $2^n$ truth-table rows
     (*Tractatus* 4.211 & 5.134).
   - Truth-grounds $T_p$ and conditional probability $P(r \mid s) = T_{r \wedge s} / T_s$
     (*Tractatus* 5.15).
   - Wittgensteinian independence (`TractarianIndependent r s`): $r$ and $s$ share
     no atomic truth-arguments (*Tractatus* 5.152).
3. **Proof 2 — Pinning Down a Specific $P(r \mid s) = 0.5$ via World-Level Involution**:
   - `tractatus_5_152` / `tractatus_5_152_both_elementary`: direct `P(r | s) = 0.5`
     statements whenever `r` is elementary and independent of satisfiable `s`.
   - `independent_elementary_prob_half`: any two distinct elementary propositions
     $r$ and $s$ are independent and give $P(r \mid s) = 0.5$ and $P(s \mid r) = 0.5$.
   - `elementary_given_independent_prob_half`: for any elementary proposition $r$ and
     any satisfiable proposition $s$ independent of $r$, $P(r \mid s) = 0.5$.
   - `weightedP_half_of_involution`: generalizes to *any* (not necessarily uniform)
     probability measure $\mu$ on worlds invariant under a world-level involution $\tau$
     that preserves $s$ and flips $r$ on $T_s$.
   - `prob_half_iff_exists_involution`: exact bi-implication — under Wittgenstein's
     counting measure, $P(r \mid s) = 0.5$ if and only if there exists a world-level
     involution preserving $T_s$ and swapping $r$ with $\neg r$ inside $T_s$.
4. **The Ogden–Ramsey Translation Discrepancy in *Tractatus* 5.152 (Counterexample)**:
   - The German original specifies *"Zwei Elementarsätze geben einander die Wahrscheinlichkeit 1/2"*
     (true per proposition; proved above), whereas the Ogden–Ramsey English translation broadens
     this to *"Independent propositions (e.g. any two elementary propositions)..."*.
   - `tractatus_5_152_counterexample`: with $n = 3$, $r = p_2 \wedge p_3$ and $s = p_1$
     are Tractarian-independent and $s$ is satisfiable, yet $P(r \mid s) = 1/4 \ne 0.5$
     and $P(\neg r \mid s) = 3/4$.
   - Computational verification across all 16 truth-functions independent of $s = p_1$:
     exactly 6 give $0.5$, while the global average across all 16 is still $0.5$.
5. **Proof 1 — The Uphill/Downhill Theorem (Polarity-Blind Expectation)**:
   - `exists_pair_partition_of_fpf_involution`: any finite negation-closed collection
     of propositions partitions into disjoint complementary pairs $\{(A_i, \neg A_i)\}_{i=1}^N$.
   - `uphill_downhill_average`: for *any* complement-conserving probability assignment
     $P(A) + P(\neg A) = 1$ (even a wildly biased empirical one), the average over any
     non-empty finite negation-closed collection is identically $0.5$.
   - `uphill_downhill_limit`: along any sequence $F_0, F_1, F_2, \dots$ of non-empty
     negation-closed collections, the sequence of averages converges to $0.5$.
   - `tractarian_uphill_downhill`: instantiation to propositions independent of $s$
     under any weighted measure $\mu$ with $\mu(s) > 0$.
-/

namespace LogicalProbability

/-! ## Section 1: Exact Rational Numbers (`Q`) -/

section Rationals

/-- Unreduced rational fraction `num / den` with strictly positive denominator. -/
structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreQ

def equiv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : PreQ) : equiv a a := rfl

theorem equiv_symm {a b : PreQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : PreQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at hab hbc ⊢
  have hb : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * (c.den : Int) * (b.den : Int)
      = a.num * (b.den : Int) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
    _ = b.num * (a.den : Int) * (c.den : Int) := by rw [hab]
    _ = b.num * (c.den : Int) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    _ = c.num * (b.den : Int) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]

instance setoid : Setoid PreQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def add (a b : PreQ) : PreQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreQ) : PreQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PreQ) : PreQ :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h' : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

def abs (a : PreQ) : PreQ :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def lt (a b : PreQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

theorem add_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  unfold equiv add at *
  simp only [Int.ofNat_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
    calc
      a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b₁.den : Int) ((a₂.den : Int) * _),
                Int.mul_assoc, Int.mul_comm (b₂.den : Int) (b₁.den : Int), ← Int.mul_assoc,
                ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₁.den : Int) ((b₁.den : Int) * _),
                Int.mul_assoc (b₁.den : Int), Int.mul_comm (b₁.den : Int) ((b₂.den : Int) * _),
                Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
  have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
    calc
      b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₂.den : Int) (b₂.den : Int),
                ← Int.mul_assoc (a₁.den : Int), Int.mul_comm (a₁.den : Int) (b₂.den : Int),
                Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₁.den : Int) (a₂.den : Int),
                ← Int.mul_assoc (b₁.den : Int), Int.mul_comm (b₁.den : Int) (a₂.den : Int),
                Int.mul_assoc (a₂.den : Int), Int.mul_comm (b₁.den : Int) (a₁.den : Int),
                ← Int.mul_assoc]
  rw [h1, h2]

theorem neg_wd {a₁ a₂ : PreQ} (ha : equiv a₁ a₂) : equiv (neg a₁) (neg a₂) := by
  unfold equiv neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold equiv mul at *
  simp only [Int.ofNat_mul]
  calc
    a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b₁.num (a₂.den : Int),
              Int.mul_comm b₁.num (a₂.den : Int), Int.mul_assoc (a₂.den : Int), ← Int.mul_assoc]
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (a₁.den : Int) b₂.num,
              Int.mul_comm (a₁.den : Int) b₂.num, Int.mul_assoc b₂.num, ← Int.mul_assoc]

theorem inv_wd {a₁ a₂ : PreQ} (ha : equiv a₁ a₂) : equiv (inv a₁) (inv a₂) := by
  unfold equiv at ha
  have hd₁ : (a₁.den : Int) > 0 := by have := a₁.den_pos; omega
  have hd₂ : (a₂.den : Int) > 0 := by have := a₂.den_pos; omega
  unfold inv equiv
  by_cases h₁ : a₁.num > 0
  · have h₂ : a₂.num > 0 := by
      have hpos : a₁.num * (a₂.den : Int) > 0 := Int.mul_pos h₁ hd₂
      rw [ha] at hpos
      by_cases hlt : a₂.num > 0
      · exact hlt
      · have hle : a₂.num * (a₁.den : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    simp only [h₁, h₂, ↓reduceDIte]
    have hn₁ : (a₁.num.natAbs : Int) = a₁.num := by omega
    have hn₂ : (a₂.num.natAbs : Int) = a₂.num := by omega
    rw [hn₁, hn₂, Int.mul_comm (a₁.den : Int), Int.mul_comm (a₂.den : Int), ha]
  · by_cases h₁' : a₁.num < 0
    · have h₂_not_pos : ¬ a₂.num > 0 := by
        intro h2p
        have hneg : a₁.num * (a₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h₁' hd₂
        have hpos : a₂.num * (a₁.den : Int) > 0 := Int.mul_pos h2p hd₁
        omega
      have h₂' : a₂.num < 0 := by
        have hneg : a₁.num * (a₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h₁' hd₂
        rw [ha] at hneg
        by_cases hlt : a₂.num < 0
        · exact hlt
        · have hge' : a₂.num * (a₁.den : Int) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          omega
      simp only [h₁, h₁', h₂_not_pos, h₂', ↓reduceDIte]
      have hn₁ : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have hn₂ : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [hn₁, hn₂, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (a₁.den : Int),
          Int.mul_comm (a₂.den : Int), ha]
    · have ha₁0 : a₁.num = 0 := by omega
      have ha₂0 : a₂.num = 0 := by
        rw [ha₁0, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      simp [ha₁0, ha₂0]

theorem abs_wd {a₁ a₂ : PreQ} (ha : equiv a₁ a₂) : equiv (abs a₁) (abs a₂) := by
  unfold equiv abs at *
  have h : (a₁.num * (a₂.den : Int)).natAbs = (a₂.num * (a₁.den : Int)).natAbs :=
    congrArg Int.natAbs ha
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_ofNat, Int.natAbs_ofNat] at h
  show (a₁.num.natAbs : Int) * (a₂.den : Int) = (a₂.num.natAbs : Int) * (a₁.den : Int)
  rw [← Int.ofNat_mul, ← Int.ofNat_mul, h]

theorem lt_wd {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    lt a₁ b₁ ↔ lt a₂ b₂ := by
  unfold equiv lt at *
  have hd₁ : (a₁.den : Int) > 0 := by have := a₁.den_pos; omega
  have hd₂ : (a₂.den : Int) > 0 := by have := a₂.den_pos; omega
  have he₁ : (b₁.den : Int) > 0 := by have := b₁.den_pos; omega
  have he₂ : (b₂.den : Int) > 0 := by have := b₂.den_pos; omega
  have hpos1 : (a₂.den : Int) * (b₂.den : Int) > 0 := Int.mul_pos hd₂ he₂
  have hpos2 : (a₁.den : Int) * (b₁.den : Int) > 0 := Int.mul_pos hd₁ he₁
  have hmul :
      a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc
      a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b₁.den : Int) ((a₂.den : Int) * _),
                Int.mul_assoc, Int.mul_comm (b₂.den : Int) (b₁.den : Int), ← Int.mul_assoc,
                ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₁.den : Int) ((b₁.den : Int) * _),
                Int.mul_assoc (b₁.den : Int), Int.mul_comm (b₁.den : Int) ((b₂.den : Int) * _),
                Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
  have hmul' :
      b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc
      b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₂.den : Int) (b₂.den : Int),
                ← Int.mul_assoc (a₁.den : Int), Int.mul_comm (a₁.den : Int) (b₂.den : Int),
                Int.mul_assoc (b₂.den : Int), ← Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a₁.den : Int) (a₂.den : Int),
                ← Int.mul_assoc (b₁.den : Int), Int.mul_comm (b₁.den : Int) (a₂.den : Int),
                Int.mul_assoc (a₂.den : Int), Int.mul_comm (b₁.den : Int) (a₁.den : Int),
                ← Int.mul_assoc]
  constructor
  · intro h
    have h1 := Int.mul_lt_mul_of_pos_right h hpos1
    rw [hmul, hmul'] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (by omega)
  · intro h
    have h1 := Int.mul_lt_mul_of_pos_right h hpos2
    rw [← hmul, ← hmul'] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (by omega)

end PreQ

/-- Exact rational numbers $\mathbb{Q}$. -/
def Q : Type := Quotient PreQ.setoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q :=
  Quotient.mk PreQ.setoid ⟨n, d, hd⟩

def ofNat (n : Nat) : Q := mk n 1 Nat.zero_lt_one

instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

/-- Support exact decimal literals such as `0.5` and `0.25` in `Q`. -/
instance : OfScientific Q where
  ofScientific mantissa expSign exp :=
    if expSign then
      mk mantissa (10 ^ exp) (Nat.pow_pos (by omega))
    else
      mk (mantissa * 10 ^ exp) 1 Nat.zero_lt_one

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (PreQ.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (PreQ.neg a))
    (fun _ _ ha => Quotient.sound (PreQ.neg_wd ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (PreQ.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_wd ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (PreQ.inv a))
    (fun _ _ ha => Quotient.sound (PreQ.inv_wd ha))

def div (a b : Q) : Q := mul a (inv b)

def abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (PreQ.abs a))
    (fun _ _ ha => Quotient.sound (PreQ.abs_wd ha))

def lt : Q → Q → Prop :=
  Quotient.lift₂ PreQ.lt (fun _ _ _ _ ha hb => propext (PreQ.lt_wd ha hb))

def le (a b : Q) : Prop := lt a b ∨ a = b

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => mul (pow a n) a

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LT Q := ⟨lt⟩
instance : LE Q := ⟨le⟩
instance : HPow Q Nat Q := ⟨pow⟩

theorem eq_iff {n₁ n₂ : Int} {d₁ d₂ : Nat} {h₁ : 0 < d₁} {h₂ : 0 < d₂} :
    mk n₁ d₁ h₁ = mk n₂ d₂ h₂ ↔ n₁ * (d₂ : Int) = n₂ * (d₁ : Int) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

instance : DecidableEq Q :=
  fun x y =>
    Quotient.recOnSubsingleton₂ x y fun a b =>
      if h : a.num * (b.den : Int) = b.num * (a.den : Int) then
        isTrue (Quotient.sound h)
      else
        isFalse (fun heq => h (Quotient.exact heq))

theorem add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.ind₂ (fun x y => Quotient.sound ?_) a b
  show PreQ.equiv (PreQ.add x y) (PreQ.add y x)
  unfold PreQ.equiv PreQ.add
  simp only [Int.ofNat_mul]
  rw [Int.add_comm (x.num * y.den), Int.mul_comm (y.den : Int) (x.den : Int)]

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      induction c using Quotient.ind with
      | _ z =>
        apply Quotient.sound
        show PreQ.equiv (PreQ.add (PreQ.add x y) z) (PreQ.add x (PreQ.add y z))
        unfold PreQ.equiv PreQ.add
        simp only [Int.ofNat_mul]
        rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
        have h1 : x.num * y.den * z.den * (x.den * (y.den * z.den)) =
                  x.num * (y.den * z.den) * (x.den * y.den * z.den) := by
          simp only [Int.mul_assoc]
        have h2 : y.num * x.den * z.den * (x.den * (y.den * z.den)) =
                  y.num * z.den * x.den * (x.den * y.den * z.den) := by
          rw [Int.mul_assoc (y.num), Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
          simp only [Int.mul_assoc]
        have h3 : z.num * (x.den * y.den) * (x.den * (y.den * z.den)) =
                  z.num * y.den * x.den * (x.den * y.den * z.den) := by
          simp only [Int.mul_assoc]
          rw [← Int.mul_assoc (x.den : Int) (y.den : Int) ((x.den : Int) * _),
              Int.mul_comm (x.den : Int) (y.den : Int), Int.mul_assoc]
        rw [h1, h2, h3, Int.add_assoc]

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    show PreQ.equiv (PreQ.add ⟨0, 1, Nat.zero_lt_one⟩ x) x
    unfold PreQ.equiv PreQ.add
    simp

theorem add_zero (a : Q) : a + (0 : Q) = a := by
  rw [add_comm, zero_add]

theorem add_neg_self (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    show PreQ.equiv (PreQ.add x (PreQ.neg x)) ⟨0, 1, Nat.zero_lt_one⟩
    unfold PreQ.equiv PreQ.add PreQ.neg
    simp [Int.neg_mul]
    omega

theorem sub_self (a : Q) : a - a = 0 := add_neg_self a

theorem mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.ind₂ (fun x y => Quotient.sound ?_) a b
  show PreQ.equiv (PreQ.mul x y) (PreQ.mul y x)
  unfold PreQ.equiv PreQ.mul
  simp only [Int.ofNat_mul]
  rw [Int.mul_comm x.num y.num, Int.mul_comm (y.den : Int) (x.den : Int)]

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      induction c using Quotient.ind with
      | _ z =>
        apply Quotient.sound
        show PreQ.equiv (PreQ.mul (PreQ.mul x y) z) (PreQ.mul x (PreQ.mul y z))
        unfold PreQ.equiv PreQ.mul
        simp only [Int.ofNat_mul, Int.mul_assoc]

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    show PreQ.equiv (PreQ.mul ⟨1, 1, Nat.zero_lt_one⟩ x) x
    unfold PreQ.equiv PreQ.mul
    simp

theorem mul_one (a : Q) : a * (1 : Q) = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      induction c using Quotient.ind with
      | _ z =>
        apply Quotient.sound
        show PreQ.equiv (PreQ.mul (PreQ.add x y) z) (PreQ.add (PreQ.mul x z) (PreQ.mul y z))
        unfold PreQ.equiv PreQ.add PreQ.mul
        simp only [Int.ofNat_mul]
        rw [Int.add_mul, Int.add_mul, Int.add_mul]
        have h1 : x.num * y.den * z.num * (x.den * z.den * (y.den * z.den)) =
                  x.num * z.num * (y.den * z.den) * (x.den * y.den * z.den) := by
          have t1 : x.num * (y.den : Int) * z.num = x.num * z.num * (y.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (y.den : Int) z.num, ← Int.mul_assoc]
          have t2 : (x.den : Int) * (z.den : Int) * ((y.den : Int) * (z.den : Int)) =
                    (z.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
            rw [Int.mul_comm (x.den : Int) (z.den : Int), Int.mul_assoc (z.den : Int),
                ← Int.mul_assoc (x.den : Int)]
          rw [t1, t2, Int.mul_assoc (x.num * z.num), ← Int.mul_assoc (y.den : Int) (z.den : Int),
              ← Int.mul_assoc (x.num * z.num)]
        have h2 : y.num * x.den * z.num * (x.den * z.den * (y.den * z.den)) =
                  y.num * z.num * (x.den * z.den) * (x.den * y.den * z.den) := by
          have t1 : y.num * (x.den : Int) * z.num = y.num * z.num * (x.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (x.den : Int) z.num, ← Int.mul_assoc]
          have t2 : (x.den : Int) * (z.den : Int) * ((y.den : Int) * (z.den : Int)) =
                    (z.den : Int) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) := by
            rw [Int.mul_comm (x.den : Int) (z.den : Int), Int.mul_assoc (z.den : Int),
                ← Int.mul_assoc (x.den : Int)]
          rw [t1, t2, Int.mul_assoc (y.num * z.num), ← Int.mul_assoc (x.den : Int) (z.den : Int),
              ← Int.mul_assoc (y.num * z.num)]
        rw [h1, h2]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  rw [mul_comm, right_distrib, mul_comm b a, mul_comm c a]

theorem add_div (a b c : Q) : (a + b) / c = a / c + b / c :=
  right_distrib a b (inv c)

theorem div_self {a : Q} (ha : a ≠ 0) : a / a = 1 := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    show PreQ.equiv (PreQ.mul x (PreQ.inv x)) ⟨1, 1, Nat.zero_lt_one⟩
    have hnum : x.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      show PreQ.equiv x ⟨0, 1, Nat.zero_lt_one⟩
      unfold PreQ.equiv
      simp [h0]
    unfold PreQ.equiv PreQ.mul PreQ.inv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte, Int.ofNat_mul, Int.mul_one, Int.one_mul]
      have hn : (x.num.natAbs : Int) = x.num := by omega
      rw [hn, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.mul_comm]
    · have hn' : x.num < 0 := by omega
      simp only [hp, hn', ↓reduceDIte, Int.ofNat_mul, Int.mul_one, Int.one_mul]
      have hn : (x.num.natAbs : Int) = -x.num := by omega
      rw [hn, show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one,
          Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  show PreQ.equiv ⟨↑(m + n), 1, Nat.zero_lt_one⟩ (PreQ.add ⟨↑m, 1, Nat.zero_lt_one⟩ ⟨↑n, 1, Nat.zero_lt_one⟩)
  unfold PreQ.equiv PreQ.add
  simp [Int.ofNat_add]

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat n ≠ 0 := by
  intro h
  have hq : (n : Int) * 1 = 0 * 1 := Quotient.exact h
  omega

theorem half_eq_one_div_two : (0.5 : Q) = (1 : Q) / (2 : Q) := by
  apply Quotient.sound
  rfl

theorem half_add_half : (0.5 : Q) + (0.5 : Q) = 1 := by
  apply Quotient.sound
  rfl

/-- Core algebraic step of Proof 2: if $x + y = 1$ and $x = y$, then $x = 0.5$. -/
theorem eq_half_of_add_eq_one_of_eq {x y : Q} (hsum : x + y = 1) (heq : x = y) :
    x = 0.5 := by
  have h2 : x + x = 1 := by rwa [← heq] at hsum
  calc
    x = (1 : Q) * x := (one_mul x).symm
    _ = ((0.5 : Q) + 0.5) * x := by rw [half_add_half]
    _ = (0.5 : Q) * x + (0.5 : Q) * x := right_distrib 0.5 0.5 x
    _ = (0.5 : Q) * (x + x) := (left_distrib 0.5 x x).symm
    _ = (0.5 : Q) * 1 := by rw [h2]
    _ = 0.5 := mul_one 0.5

/-- If $a + a = b$ and $b \ne 0$, then $a / b = 0.5$. -/
theorem div_eq_half_of_add_self {a b : Q} (hb : b ≠ 0) (h : a + a = b) :
    a / b = 0.5 := by
  apply eq_half_of_add_eq_one_of_eq (y := a / b) _ rfl
  rw [← add_div, h, div_self hb]

theorem ofNat_div_eq_mk (m n : Nat) (hn : 0 < n) :
    ofNat m / ofNat n = mk m n hn := by
  apply Quotient.sound
  show PreQ.equiv (PreQ.mul ⟨m, 1, Nat.zero_lt_one⟩ (PreQ.inv ⟨n, 1, Nat.zero_lt_one⟩)) ⟨m, n, hn⟩
  have hpos : (n : Int) > 0 := by omega
  unfold PreQ.equiv PreQ.mul PreQ.inv
  simp only [hpos, ↓reduceDIte, Int.natAbs_ofNat, Int.ofNat_mul, Int.mul_one, Int.one_mul,
    Int.mul_assoc]

theorem abs_zero : abs 0 = 0 := rfl

theorem zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    show PreQ.equiv (PreQ.mul ⟨0, 1, Nat.zero_lt_one⟩ x) ⟨0, 1, Nat.zero_lt_one⟩
    unfold PreQ.equiv PreQ.mul
    simp

theorem mul_zero (a : Q) : a * (0 : Q) = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      show PreQ.equiv (PreQ.mul (PreQ.neg x) y) (PreQ.neg (PreQ.mul x y))
      unfold PreQ.equiv PreQ.mul PreQ.neg
      simp [Int.neg_mul]

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    show PreQ.equiv (PreQ.neg (PreQ.neg x)) x
    unfold PreQ.equiv PreQ.neg
    simp

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      show PreQ.equiv (PreQ.neg (PreQ.add x y)) (PreQ.add (PreQ.neg x) (PreQ.neg y))
      unfold PreQ.equiv PreQ.add PreQ.neg
      simp [Int.neg_add, Int.neg_mul]

theorem neg_zero : -(0 : Q) = 0 := by
  apply Quotient.sound
  rfl

theorem neg_one_mul (a : Q) : (-1 : Q) * a = -a := by
  rw [neg_mul, one_mul]

theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl

theorem add_sub_cancel (a b : Q) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_self, add_zero]

theorem sub_add_cancel (a b : Q) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg_self, add_zero]

theorem add_left_cancel {a b c : Q} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  dsimp only at h1
  rw [← add_assoc, ← add_assoc, add_comm (-a) a, add_neg_self, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : Q} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem sub_eq_zero {a b : Q} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun x => x + b) h
    dsimp only at this
    rw [sub_add_cancel, zero_add] at this
    exact this
  · intro h
    rw [h, sub_self]

theorem mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      constructor
      · intro h
        have hq : x.num * y.num * 1 = 0 * ((x.den * y.den : Nat) : Int) := Quotient.exact h
        simp only [Int.mul_one, Int.zero_mul] at hq
        rcases Int.mul_eq_zero.mp hq with hx | hy
        · left
          apply Quotient.sound
          show PreQ.equiv x ⟨0, 1, Nat.zero_lt_one⟩
          unfold PreQ.equiv
          simp [hx]
        · right
          apply Quotient.sound
          show PreQ.equiv y ⟨0, 1, Nat.zero_lt_one⟩
          unfold PreQ.equiv
          simp [hy]
      · rintro (h | h)
        · rw [h, zero_mul]
        · rw [h, mul_zero]

theorem eq_zero_of_eq_neg {a : Q} (h : a = -a) : a = 0 := by
  have h2 : a + a = 0 := by
    conv => lhs; rhs; rw [h]
    exact add_neg_self a
  have hmul : (2 : Q) * a = 0 := by
    have h2' : (2 : Q) = 1 + 1 := by apply Quotient.sound; rfl
    rw [h2', right_distrib, one_mul, h2]
  rcases mul_eq_zero.mp hmul with h20 | ha0
  · exact absurd h20 (ofNat_ne_zero (n := 2) (by omega))
  · exact ha0

theorem sq_eq (a : Q) : a ^ 2 = a * a := by
  change (1 * a) * a = a * a
  rw [one_mul]

theorem sq_eq_zero_iff {a : Q} : a ^ 2 = 0 ↔ a = 0 := by
  rw [sq_eq, mul_eq_zero]
  exact ⟨fun h => h.elim id id, Or.inl⟩

theorem two_mul_half : (2 : Q) * (1 / 2) = 1 := by
  apply Quotient.sound; rfl

theorem one_sub_half : (1 : Q) - 1 / 2 = 1 / 2 := by
  apply Quotient.sound; rfl

theorem le_mk_iff (x y : PreQ) :
    Q.le (Quotient.mk PreQ.setoid x) (Quotient.mk PreQ.setoid y) ↔
      x.num * (y.den : Int) ≤ y.num * (x.den : Int) := by
  change PreQ.lt x y ∨ Quotient.mk PreQ.setoid x = Quotient.mk PreQ.setoid y ↔ _
  unfold PreQ.lt
  constructor
  · rintro (hlt | heq)
    · omega
    · have hq : PreQ.equiv x y := Quotient.exact heq
      unfold PreQ.equiv at hq
      omega
  · intro hle
    by_cases heq : x.num * (y.den : Int) = y.num * (x.den : Int)
    · exact Or.inr (Quotient.sound heq)
    · exact Or.inl (by omega)

theorem nonneg_mk_iff (x : PreQ) :
    (0 : Q) ≤ Quotient.mk PreQ.setoid x ↔ 0 ≤ x.num := by
  change Q.le (Quotient.mk PreQ.setoid ⟨0, 1, Nat.zero_lt_one⟩) (Quotient.mk PreQ.setoid x) ↔ _
  rw [le_mk_iff]
  simp

theorem le_refl (a : Q) : a ≤ a := Or.inr rfl

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      rw [nonneg_mk_iff] at ha hb
      change (0 : Q) ≤ Quotient.mk PreQ.setoid (PreQ.add x y)
      rw [nonneg_mk_iff]
      dsimp only [PreQ.add]
      have h1 : 0 ≤ x.num * (y.den : Int) := Int.mul_nonneg ha (by have := y.den_pos; omega)
      have h2 : 0 ≤ y.num * (x.den : Int) := Int.mul_nonneg hb (by have := x.den_pos; omega)
      omega

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      rw [nonneg_mk_iff] at ha hb
      change (0 : Q) ≤ Quotient.mk PreQ.setoid (PreQ.mul x y)
      rw [nonneg_mk_iff]
      exact Int.mul_nonneg ha hb

theorem sq_nonneg (a : Q) : 0 ≤ a ^ 2 := by
  rw [sq_eq]
  induction a using Quotient.ind with
  | _ x =>
    change (0 : Q) ≤ Quotient.mk PreQ.setoid (PreQ.mul x x)
    rw [nonneg_mk_iff]
    by_cases hx : 0 ≤ x.num
    · exact Int.mul_nonneg hx hx
    · have hx' : 0 ≤ -x.num := by omega
      have := Int.mul_nonneg hx' hx'
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
      exact this

theorem le_add_of_nonneg_right {a b : Q} (hb : 0 ≤ b) : a ≤ a + b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      rw [nonneg_mk_iff] at hb
      change Q.le (Quotient.mk PreQ.setoid x) (Quotient.mk PreQ.setoid (PreQ.add x y))
      rw [le_mk_iff]
      dsimp only [PreQ.add]
      simp only [Int.ofNat_mul, Int.add_mul]
      have h1 : x.num * ((x.den : Int) * (y.den : Int)) = x.num * (y.den : Int) * (x.den : Int) := by
        rw [Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
      have h2 : 0 ≤ y.num * (x.den : Int) * (x.den : Int) :=
        Int.mul_nonneg (Int.mul_nonneg hb (by have := x.den_pos; omega)) (by have := x.den_pos; omega)
      omega

theorem add_eq_zero_iff_of_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hab
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        rw [nonneg_mk_iff] at ha hb
        have hq : (x.num * (y.den : Int) + y.num * (x.den : Int)) * 1 =
            0 * ((x.den * y.den : Nat) : Int) := Quotient.exact hab
        simp only [Int.mul_one, Int.zero_mul] at hq
        have h1 : 0 ≤ x.num * (y.den : Int) := Int.mul_nonneg ha (by have := y.den_pos; omega)
        have h2 : 0 ≤ y.num * (x.den : Int) := Int.mul_nonneg hb (by have := x.den_pos; omega)
        have hx0 : x.num * (y.den : Int) = 0 := by omega
        have hy0 : y.num * (x.den : Int) = 0 := by omega
        have hx : x.num = 0 := by
          rcases Int.mul_eq_zero.mp hx0 with h | h
          · exact h
          · have := y.den_pos; omega
        have hy : y.num = 0 := by
          rcases Int.mul_eq_zero.mp hy0 with h | h
          · exact h
          · have := x.den_pos; omega
        constructor
        · apply Quotient.sound; show PreQ.equiv x ⟨0, 1, Nat.zero_lt_one⟩; unfold PreQ.equiv; simp [hx]
        · apply Quotient.sound; show PreQ.equiv y ⟨0, 1, Nat.zero_lt_one⟩; unfold PreQ.equiv; simp [hy]
  · rintro ⟨rfl, rfl⟩
    exact add_zero 0

end Q

/-- Finite sum of rational values over a list. -/
def sumQ {α : Type _} (f : α → Q) : List α → Q
  | [] => 0
  | x :: xs => f x + sumQ f xs

theorem sumQ_nil {α : Type _} (f : α → Q) : sumQ f [] = 0 := rfl

theorem sumQ_cons {α : Type _} (f : α → Q) (x : α) (xs : List α) :
    sumQ f (x :: xs) = f x + sumQ f xs := rfl

theorem sumQ_zero {α : Type _} : ∀ l : List α, sumQ (fun _ => (0 : Q)) l = 0
  | [] => rfl
  | _ :: xs => by simp only [sumQ_cons, sumQ_zero xs, Q.zero_add]

theorem sumQ_add {α : Type _} (f g : α → Q) :
    ∀ l : List α, sumQ (fun x => f x + g x) l = sumQ f l + sumQ g l
  | [] => (Q.add_zero 0).symm
  | x :: xs => by
      simp only [sumQ_cons, sumQ_add f g xs]
      rw [Q.add_assoc, ← Q.add_assoc (g x), Q.add_comm (g x) (sumQ f xs),
          Q.add_assoc (sumQ f xs), ← Q.add_assoc]

theorem sumQ_neg {α : Type _} (f : α → Q) :
    ∀ l : List α, sumQ (fun x => -(f x)) l = -(sumQ f l)
  | [] => Q.neg_zero.symm
  | x :: xs => by
      simp only [sumQ_cons, sumQ_neg f xs]
      rw [Q.neg_add]

theorem sumQ_mul_left {α : Type _} (c : Q) (f : α → Q) :
    ∀ l : List α, sumQ (fun x => c * f x) l = c * sumQ f l
  | [] => (Q.mul_zero c).symm
  | x :: xs => by
      simp only [sumQ_cons, sumQ_mul_left c f xs, Q.left_distrib]

theorem sumQ_mul_right {α : Type _} (f : α → Q) (c : Q) :
    ∀ l : List α, sumQ (fun x => f x * c) l = sumQ f l * c
  | [] => (Q.zero_mul c).symm
  | x :: xs => by
      simp only [sumQ_cons, sumQ_mul_right f c xs, Q.right_distrib]

theorem sumQ_append {α : Type _} (f : α → Q) :
    ∀ l₁ l₂ : List α, sumQ f (l₁ ++ l₂) = sumQ f l₁ + sumQ f l₂
  | [], l₂ => (Q.zero_add _).symm
  | x :: xs, l₂ => by
      simp only [List.cons_append, sumQ_cons, sumQ_append f xs l₂, Q.add_assoc]

theorem sumQ_flatMap {α β : Type _} (f : β → Q) (g : α → List β) :
    ∀ l : List α, sumQ f (l.flatMap g) = sumQ (fun x => sumQ f (g x)) l
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, sumQ_append, sumQ_cons, sumQ_flatMap f g xs]

theorem sumQ_const_one {α : Type _} :
    ∀ l : List α, sumQ (fun _ => (1 : Q)) l = Q.ofNat l.length
  | [] => rfl
  | _ :: xs => by
      simp only [sumQ_cons, sumQ_const_one xs, List.length_cons]
      rw [Nat.add_comm, Q.ofNat_add]
      rfl

theorem sumQ_map {α β : Type _} (f : β → Q) (g : α → β) :
    ∀ l : List α, sumQ f (l.map g) = sumQ (fun x => f (g x)) l
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, sumQ_cons, sumQ_map f g xs]

theorem sumQ_congr {α : Type _} {f g : α → Q} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : sumQ f l = sumQ g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumQ_cons]
      rw [h x (List.mem_cons_self _ _), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumQ_perm {α : Type _} (f : α → Q) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    sumQ f l₁ = sumQ f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumQ_cons, ih]
  | swap x y l =>
      simp only [sumQ_cons]
      rw [← Q.add_assoc, Q.add_comm (f y) (f x), Q.add_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sumQ_nonneg {α : Type _} {f : α → Q} :
    ∀ {l : List α}, (∀ x ∈ l, 0 ≤ f x) → 0 ≤ sumQ f l
  | [], _ => Q.le_refl 0
  | x :: _, h =>
      Q.add_nonneg (h x (List.mem_cons_self _ _))
        (sumQ_nonneg (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumQ_eq_zero_iff_of_nonneg {α : Type _} {f : α → Q} :
    ∀ {l : List α}, (∀ x ∈ l, 0 ≤ f x) → (sumQ f l = 0 ↔ ∀ x ∈ l, f x = 0)
  | [], _ => ⟨(fun _ _ h => nomatch h), fun _ => rfl⟩
  | x :: xs, h => by
      have hx : 0 ≤ f x := h x (List.mem_cons_self _ _)
      have hxs : ∀ y ∈ xs, 0 ≤ f y := fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [sumQ_cons, Q.add_eq_zero_iff_of_nonneg hx (sumQ_nonneg hxs),
          sumQ_eq_zero_iff_of_nonneg hxs]
      constructor
      · rintro ⟨hx0, hxs0⟩ y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx0
        · exact hxs0 y hy'
      · intro hall
        exact ⟨hall x (List.mem_cons_self _ _), fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩

/-- Arithmetic average of a rational-valued function over a finite list. -/
def avgQ {α : Type _} (f : α → Q) (l : List α) : Q :=
  sumQ f l / Q.ofNat l.length

end Rationals

/-! ## Section 2: General List & Involution Lemmas -/

section InvolutionLemmas

private theorem mem_split {α : Type _} {a : α} {l : List α} (h : a ∈ l) :
    ∃ s t, l = s ++ a :: t := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      cases h with
      | head => exact ⟨[], xs, rfl⟩
      | tail _ h' =>
          rcases ih h' with ⟨s, t, rfl⟩
          exact ⟨x :: s, t, rfl⟩

/-- Two duplicate-free lists with the same elements are permutations of one another. -/
theorem perm_of_nodup_of_mem_iff {α : Type _} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], [], _, _, _ => List.Perm.nil
  | [], y :: ys, _, _, hmem =>
      absurd ((hmem y).mpr (List.mem_cons_self _ _)) (by simp)
  | x :: xs, l₂, h₁, h₂, hmem => by
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp h₁).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp h₁).2
      have hx_in_l₂ : x ∈ l₂ := (hmem x).mp (List.mem_cons_self _ _)
      rcases mem_split hx_in_l₂ with ⟨s, t, rfl⟩
      have hperm_l₂ : (x :: (s ++ t)).Perm (s ++ x :: t) := List.perm_middle.symm
      have hst_nd_cons : (x :: (s ++ t)).Nodup := (hperm_l₂.nodup_iff).mpr h₂
      have hx_not_st : x ∉ s ++ t := (List.nodup_cons.mp hst_nd_cons).1
      have hst_nd : (s ++ t).Nodup := (List.nodup_cons.mp hst_nd_cons).2
      have hmem' : ∀ y, y ∈ xs ↔ y ∈ s ++ t := by
        intro y
        constructor
        · intro hy
          have hne : y ≠ x := fun heq => hx_not_xs (heq ▸ hy)
          have hin : y ∈ s ++ x :: t := (hmem y).mp (List.mem_cons_of_mem _ hy)
          have hin' : y ∈ x :: (s ++ t) := (hperm_l₂.mem_iff).mpr hin
          cases hin' with
          | head => exact absurd rfl hne
          | tail _ hst => exact hst
        · intro hy
          have hne : y ≠ x := fun heq => hx_not_st (heq ▸ hy)
          have hin : y ∈ x :: (s ++ t) := List.mem_cons_of_mem _ hy
          have hin' : y ∈ s ++ x :: t := (hperm_l₂.mem_iff).mp hin
          have hin_x : y ∈ x :: xs := (hmem y).mpr hin'
          cases hin_x with
          | head => exact absurd rfl hne
          | tail _ hxs => exact hxs
      have ih : xs.Perm (s ++ t) := perm_of_nodup_of_mem_iff hxs_nd hst_nd hmem'
      exact (ih.cons x).trans hperm_l₂

/-- Mapping an injective function over a duplicate-free list preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type _} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
      have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj hxs⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hx (hinj y x hfy ▸ hy)

/-- An involution mapping a duplicate-free list into itself permutes that list. -/
theorem perm_map_involution {α : Type _} {l : List α} {τ : α → α}
    (hnodup : l.Nodup)
    (hinv : ∀ x, τ (τ x) = x)
    (hclosed : ∀ x, x ∈ l → τ x ∈ l) :
    (l.map τ).Perm l := by
  have hinj : ∀ x y, τ x = τ y → x = y := by
    intro x y h
    have := congrArg τ h
    simpa [hinv] using this
  have hmap_nd : (l.map τ).Nodup := nodup_map_of_inj hinj hnodup
  apply perm_of_nodup_of_mem_iff hmap_nd hnodup
  intro y
  constructor
  · intro hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hclosed x hx
  · intro hy
    exact List.mem_map.mpr ⟨τ y, hclosed y hy, hinv y⟩

/--
Step 1 of Proof 1 (Uphill/Downhill Pairing):
Any finite duplicate-free collection closed under a fixed-point-free involution
partitions cleanly into disjoint complementary pairs `{(Aᵢ, ¬Aᵢ)}`.
-/
theorem exists_pair_partition_of_fpf_involution {α : Type _}
    {neg : α → α} (hinv : ∀ a, neg (neg a) = a) (hfpf : ∀ a, neg a ≠ a) :
    ∀ (L : List α), L.Nodup → (∀ a, a ∈ L → neg a ∈ L) →
      ∃ pairs : List (α × α),
        (∀ p ∈ pairs, p.2 = neg p.1) ∧
        (pairs.flatMap (fun p => [p.1, p.2])).Perm L ∧
        L.length = 2 * pairs.length := by
  intro L
  suffices h : ∀ n (L : List α), L.length ≤ n → L.Nodup → (∀ a, a ∈ L → neg a ∈ L) →
      ∃ pairs : List (α × α),
        (∀ p ∈ pairs, p.2 = neg p.1) ∧
        (pairs.flatMap (fun p => [p.1, p.2])).Perm L ∧
        L.length = 2 * pairs.length by
    exact h L.length L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro L hlen _ _
      cases L with
      | nil => exact ⟨[], by simp, List.Perm.nil, rfl⟩
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro L hlen hnd hclosed
      cases L with
      | nil => exact ⟨[], by simp, List.Perm.nil, rfl⟩
      | cons a rest =>
          have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hnd).1
          have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
          have hnega_in_L : neg a ∈ a :: rest := hclosed a (List.mem_cons_self _ _)
          have hnega_in_rest : neg a ∈ rest := by
            rcases List.mem_cons.mp hnega_in_L with h | h
            · exact absurd h (hfpf a)
            · exact h
          rcases mem_split hnega_in_rest with ⟨u, v, rfl⟩
          let rest' := u ++ v
          have hperm_rest : (neg a :: rest').Perm (u ++ neg a :: v) := List.perm_middle.symm
          have hperm_L : (a :: neg a :: rest').Perm (a :: (u ++ neg a :: v)) :=
            hperm_rest.cons a
          have hnd_cons : (a :: neg a :: rest').Nodup := hperm_L.nodup_iff.mpr hnd
          have ha_not_tail : a ∉ neg a :: rest' := (List.nodup_cons.mp hnd_cons).1
          have hnd_tail : (neg a :: rest').Nodup := (List.nodup_cons.mp hnd_cons).2
          have hnega_not_rest' : neg a ∉ rest' := (List.nodup_cons.mp hnd_tail).1
          have hrest'_nd : rest'.Nodup := (List.nodup_cons.mp hnd_tail).2
          have hrest'_closed : ∀ x, x ∈ rest' → neg x ∈ rest' := by
            intro x hx
            have hx_L : x ∈ a :: (u ++ neg a :: v) :=
              hperm_L.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            have hnegx_L : neg x ∈ a :: (u ++ neg a :: v) := hclosed x hx_L
            have hnegx_cons : neg x ∈ a :: neg a :: rest' := hperm_L.mem_iff.mpr hnegx_L
            rcases List.mem_cons.mp hnegx_cons with h1 | h1
            · have : x = neg a := by
                have := congrArg neg h1
                simpa [hinv] using this
              exact absurd (this ▸ hx) hnega_not_rest'
            · rcases List.mem_cons.mp h1 with h2 | h2
              · have : x = a := by
                  have := congrArg neg h2
                  simpa [hinv] using this
                exact absurd (List.mem_cons_of_mem _ (this ▸ hx)) ha_not_tail
              · exact h2
          have hlen_rest' : rest'.length ≤ n := by
            have h1 := hperm_L.length_eq
            simp only [List.length_cons] at h1 hlen ⊢
            omega
          rcases ih rest' hlen_rest' hrest'_nd hrest'_closed with ⟨pairs', hp', hperm', hlen'⟩
          refine ⟨(a, neg a) :: pairs', ?_, ?_, ?_⟩
          · intro p hp
            cases hp with
            | head => rfl
            | tail _ h => exact hp' p h
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
            exact ((hperm'.cons (neg a)).cons a).trans hperm_L
          · have h1 := hperm_L.length_eq
            simp only [List.length_cons] at h1 ⊢
            omega

end InvolutionLemmas

/-! ## Section 3: Tractarian Possible Worlds, Truth-Grounds & Conditional Probability -/

section TractarianLogic

/--
A possible world (truth-table row) over `n` elementary propositions
(*Tractatus* 4.211 & 5.134: full Cartesian product $\Omega = \{0,1\}^n$).
-/
abbrev World (n : Nat) := Fin n → Bool

/-- A Tractarian proposition (truth-function over `n` elementary propositions). -/
abbrev Propn (n : Nat) := World n → Bool

/-- Elementary proposition $p_i$. -/
def elem {n : Nat} (i : Fin n) : Propn n := fun w => w i

/-- Logical negation $\neg p$. -/
def pNot {n : Nat} (p : Propn n) : Propn n := fun w => !(p w)

/-- Logical conjunction $p \wedge q$. -/
def pAnd {n : Nat} (p q : Propn n) : Propn n := fun w => p w && q w

/-- Logical disjunction $p \vee q$. -/
def pOr {n : Nat} (p q : Propn n) : Propn n := fun w => p w || q w

/-- Logical exclusive-or $p \oplus q$. -/
def pXor {n : Nat} (p q : Propn n) : Propn n := fun w => xor (p w) (q w)

prefix:75 "¬ₗ " => pNot
infixr:35 " ∧ₗ " => pAnd
infixr:30 " ∨ₗ " => pOr

/-- Extend a world of dimension `n` with truth value `b` at coordinate `0`. -/
def consWorld {n : Nat} (b : Bool) (w : World n) : World (n + 1)
  | ⟨0, _⟩ => b
  | ⟨k + 1, hk⟩ => w ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def headWorld {n : Nat} (w : World (n + 1)) : Bool :=
  w ⟨0, Nat.zero_lt_succ n⟩

def tailWorld {n : Nat} (w : World (n + 1)) : World n :=
  fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem consWorld_eta {n : Nat} (w : World (n + 1)) :
    consWorld (headWorld w) (tailWorld w) = w := by
  funext ⟨k, hk⟩
  cases k <;> rfl

theorem consWorld_injective {n : Nat} {b₁ b₂ : Bool} {w₁ w₂ : World n}
    (h : consWorld b₁ w₁ = consWorld b₂ w₂) : b₁ = b₂ ∧ w₁ = w₂ := by
  constructor
  · exact congrFun h ⟨0, Nat.zero_lt_succ n⟩
  · funext ⟨k, hk⟩
    exact congrFun h ⟨k + 1, Nat.succ_lt_succ hk⟩

/-- Computable decidable equality on `World n` (comparing truth values on all `n` coordinates). -/
instance decidableEqWorld : ∀ {n : Nat}, DecidableEq (World n)
  | 0, w₁, w₂ => isTrue (by funext i; exact Fin.elim0 i)
  | n + 1, w₁, w₂ =>
      match decEq (headWorld w₁) (headWorld w₂),
            @decidableEqWorld n (tailWorld w₁) (tailWorld w₂) with
      | isTrue hb, isTrue ht =>
          isTrue (by rw [← consWorld_eta w₁, ← consWorld_eta w₂, hb, ht])
      | isFalse hb, _ =>
          isFalse (fun h => hb (congrArg headWorld h))
      | _, isFalse ht =>
          isFalse (fun h => ht (congrArg tailWorld h))

/-- Complete duplicate-free enumeration of all $2^n$ truth-table rows $\Omega = \{0,1\}^n$. -/
def allWorlds : (n : Nat) → List (World n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allWorlds n).map (consWorld false) ++ (allWorlds n).map (consWorld true)

theorem length_allWorlds : ∀ n : Nat, (allWorlds n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allWorlds, List.length_append, List.length_map, length_allWorlds n]
      rw [Nat.pow_succ, Nat.mul_two]

theorem mem_allWorlds : ∀ {n : Nat} (w : World n), w ∈ allWorlds n
  | 0, w => by
      have hw : w = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
      rw [hw]
      exact List.mem_cons_self _ _
  | n + 1, w => by
      simp only [allWorlds, List.mem_append, List.mem_map]
      cases hb : headWorld w
      · left
        refine ⟨tailWorld w, mem_allWorlds (tailWorld w), ?_⟩
        rw [← hb, consWorld_eta]
      · right
        refine ⟨tailWorld w, mem_allWorlds (tailWorld w), ?_⟩
        rw [← hb, consWorld_eta]

theorem nodup_allWorlds : ∀ n : Nat, (allWorlds n).Nodup
  | 0 => List.pairwise_singleton _ _
  | n + 1 => by
      simp only [allWorlds]
      have hnd := nodup_allWorlds n
      have hndF : ((allWorlds n).map (consWorld false)).Nodup :=
        nodup_map_of_inj (fun _ _ h => (consWorld_injective h).2) hnd
      have hndT : ((allWorlds n).map (consWorld true)).Nodup :=
        nodup_map_of_inj (fun _ _ h => (consWorld_injective h).2) hnd
      refine List.pairwise_append.mpr ⟨hndF, hndT, ?_⟩
      intro w₁ hw₁ w₂ hw₂ heq
      rcases List.mem_map.mp hw₁ with ⟨u₁, _, rfl⟩
      rcases List.mem_map.mp hw₂ with ⟨u₂, _, rfl⟩
      have hbf := (consWorld_injective heq).1
      cases hbf

/-- Truth-grounds $T_p$: number of truth-table rows where proposition `p` holds (*Tractatus* 5.101). -/
def truthGrounds {n : Nat} (p : Propn n) : Nat :=
  ((allWorlds n).filter p).length

/--
Wittgenstein's conditional logical probability (*Tractatus* 5.15):
$P(r \mid s) = \frac{T_{r \wedge s}}{T_s}$.
-/
def P {n : Nat} (r s : Propn n) : Q :=
  Q.ofNat (truthGrounds (r ∧ₗ s)) / Q.ofNat (truthGrounds s)

notation "P(" r " | " s ")" => P r s

/-- A proposition is elementary if it is one of the atomic propositions $p_i$. -/
def IsElementary {n : Nat} (p : Propn n) : Prop :=
  ∃ i : Fin n, p = elem i

/--
General weighted probability measure $\mu(p) = \sum_{w \in \Omega,\; p(w)} \mu(w)$
(covering arbitrary non-uniform or empirical distributions over worlds).
-/
def weightedMeasure {n : Nat} (μ : World n → Q) (p : Propn n) : Q :=
  sumQ (fun w => if p w then μ w else 0) (allWorlds n)

/-- Conditional probability $P_\mu(r \mid s) = \mu(r \wedge s) / \mu(s)$ under weight `μ`. -/
def weightedP {n : Nat} (μ : World n → Q) (r s : Propn n) : Q :=
  weightedMeasure μ (r ∧ₗ s) / weightedMeasure μ s

/-- Uniform counting weight $\mu(w) = 1$ reproduces Wittgenstein's `truthGrounds`. -/
theorem weightedMeasure_uniform {n : Nat} (p : Propn n) :
    weightedMeasure (fun _ => (1 : Q)) p = Q.ofNat (truthGrounds p) := by
  unfold weightedMeasure truthGrounds
  induction (allWorlds n) with
  | nil => rfl
  | cons w ws ih =>
      simp only [sumQ_cons, List.filter_cons]
      cases p w
      · simp only [Bool.false_eq_true, ↓reduceIte, Q.zero_add, ih]
      · simp only [↓reduceIte, List.length_cons, ih]
        rw [Nat.add_comm, Q.ofNat_add]
        rfl

theorem weightedP_uniform {n : Nat} (r s : Propn n) :
    weightedP (fun _ => (1 : Q)) r s = P r s := by
  unfold weightedP P
  rw [weightedMeasure_uniform, weightedMeasure_uniform]

/-- Partition of truth-grounds: $T_{r \wedge s} + T_{(\neg r) \wedge s} = T_s$. -/
theorem truthGrounds_add_not {n : Nat} (r s : Propn n) :
    truthGrounds (r ∧ₗ s) + truthGrounds ((¬ₗ r) ∧ₗ s) = truthGrounds s := by
  unfold truthGrounds pAnd pNot
  induction (allWorlds n) with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.filter_cons]
      cases hr : r w <;> cases hs : s w <;> simp [hr, hs] <;> omega

/-- General partition of weighted measure: $\mu(r \wedge s) + \mu((\neg r) \wedge s) = \mu(s)$. -/
theorem weightedMeasure_add_not {n : Nat} (μ : World n → Q) (r s : Propn n) :
    weightedMeasure μ (r ∧ₗ s) + weightedMeasure μ ((¬ₗ r) ∧ₗ s) = weightedMeasure μ s := by
  unfold weightedMeasure pAnd pNot
  rw [← sumQ_add]
  apply sumQ_congr
  intro w _
  cases r w <;> cases s w <;> simp [Q.zero_add, Q.add_zero]

/-- Complement axiom (Pairwise Conservation) under Wittgenstein's probability:
    $P(r \mid s) + P(\neg r \mid s) = 1$ whenever $s$ is satisfiable ($T_s > 0$). -/
theorem P_add_not {n : Nat} (r s : Propn n) (hs : 0 < truthGrounds s) :
    P r s + P (¬ₗ r) s = 1 := by
  unfold P
  rw [← Q.add_div, ← Q.ofNat_add, truthGrounds_add_not, Q.div_self (Q.ofNat_ne_zero hs)]

/-- Complement axiom under any weighted probability measure $\mu$ with $\mu(s) \ne 0$. -/
theorem weightedP_add_not {n : Nat} (μ : World n → Q) (r s : Propn n)
    (hs : weightedMeasure μ s ≠ 0) :
    weightedP μ r s + weightedP μ (¬ₗ r) s = 1 := by
  unfold weightedP
  rw [← Q.add_div, weightedMeasure_add_not, Q.div_self hs]

/-- World-level coordinate-flip involution $\tau_i : \Omega \to \Omega$ (Proof 2, Step 2). -/
def flipAt {n : Nat} (i : Fin n) (w : World n) : World n :=
  fun j => if j = i then !(w i) else w j

theorem flipAt_involutive {n : Nat} (i : Fin n) (w : World n) :
    flipAt i (flipAt i w) = w := by
  funext j
  unfold flipAt
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem elem_flipAt_self {n : Nat} (i : Fin n) (w : World n) :
    elem i (flipAt i w) = !(elem i w) := by
  simp [elem, flipAt]

theorem elem_flipAt_ne {n : Nat} {i j : Fin n} (hij : j ≠ i) (w : World n) :
    elem j (flipAt i w) = elem j w := by
  simp [elem, flipAt, hij]

/--
A proposition `p` is independent of atomic coordinate `i` when flipping `i`
never changes `p`'s truth value (i.e., `i` is not a truth-argument of `p`).
-/
def IndependentOfCoord {n : Nat} (p : Propn n) (i : Fin n) : Prop :=
  ∀ w : World n, p (flipAt i w) = p w

/--
Wittgenstein's definition of independence (*Tractatus* 5.152):
"Propositions which have no truth-arguments in common with one another we call
independent of one another."
-/
def TractarianIndependent {n : Nat} (r s : Propn n) : Prop :=
  ∀ i : Fin n, IndependentOfCoord r i ∨ IndependentOfCoord s i

theorem tractarianIndependent_symm {n : Nat} {r s : Propn n}
    (h : TractarianIndependent r s) : TractarianIndependent s r :=
  fun i => (h i).symm

theorem tractarianIndependent_not_left {n : Nat} {r s : Propn n}
    (h : TractarianIndependent r s) : TractarianIndependent (¬ₗ r) s := by
  intro i
  rcases h i with hr | hs
  · left
    intro w
    simp [pNot, hr w]
  · exact Or.inr hs

theorem elem_independentOfCoord_of_ne {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    IndependentOfCoord (elem i) j :=
  fun w => elem_flipAt_ne hij w

/-- Any two distinct elementary propositions are Tractarian-independent. -/
theorem elem_tractarianIndependent {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    TractarianIndependent (elem i) (elem j) := by
  intro k
  by_cases hk : k = i
  · right
    subst hk
    exact elem_independentOfCoord_of_ne hij.symm
  · left
    exact elem_independentOfCoord_of_ne (Ne.symm hk)

/-- If an elementary proposition `elem i` is Tractarian-independent of `s`,
    then `s` cannot depend on coordinate `i` (Proof 2, Step 3). -/
theorem independentOfCoord_of_tractarianIndependent_elem {n : Nat} {i : Fin n} {s : Propn n}
    (h : TractarianIndependent (elem i) s) : IndependentOfCoord s i := by
  rcases h i with hr | hs
  · exfalso
    have hw := hr (fun _ => false)
    simp [elem, flipAt] at hw
  · exact hs

end TractarianLogic

/-! ## Section 4: Proof 2 — Pinning Down `P(r | s) = 0.5` via World-Level Involution -/

section Proof2

private theorem filter_map_eq {α β : Type _} (f : α → β) (p : β → Bool) :
    ∀ l : List α, (l.map f).filter p = (l.filter (fun x => p (f x))).map f
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.filter_cons]
      cases p (f x) <;> simp [filter_map_eq f p xs]

/-- Any world-level involution preserves Wittgenstein's truth-ground count (*Tractatus* 5.15). -/
theorem truthGrounds_involution {n : Nat} (p : Propn n) {τ : World n → World n}
    (hinv : ∀ w, τ (τ w) = w) :
    truthGrounds (fun w => p (τ w)) = truthGrounds p := by
  unfold truthGrounds
  have hperm : ((allWorlds n).map τ).Perm (allWorlds n) :=
    perm_map_involution (nodup_allWorlds n) hinv (fun w _ => mem_allWorlds (τ w))
  have hfilt : (((allWorlds n).map τ).filter p).Perm ((allWorlds n).filter p) :=
    hperm.filter p
  have hlen := hfilt.length_eq
  rw [filter_map_eq, List.length_map] at hlen
  exact hlen

/-- Any $\tau$-invariant weighted measure $\mu$ is preserved by the involution $\tau$. -/
theorem weightedMeasure_involution {n : Nat} (μ : World n → Q) (p : Propn n)
    {τ : World n → World n} (hinv : ∀ w, τ (τ w) = w) (hμ : ∀ w, μ (τ w) = μ w) :
    weightedMeasure μ (fun w => p (τ w)) = weightedMeasure μ p := by
  unfold weightedMeasure
  have hperm : ((allWorlds n).map τ).Perm (allWorlds n) :=
    perm_map_involution (nodup_allWorlds n) hinv (fun w _ => mem_allWorlds (τ w))
  calc
    sumQ (fun w => if p (τ w) then μ w else 0) (allWorlds n)
      = sumQ (fun w => if p (τ w) then μ (τ w) else 0) (allWorlds n) := by
          apply sumQ_congr
          intro w _
          rw [hμ w]
    _ = sumQ (fun w => if p w then μ w else 0) ((allWorlds n).map τ) :=
          (sumQ_map (fun w => if p w then μ w else 0) τ (allWorlds n)).symm
    _ = sumQ (fun w => if p w then μ w else 0) (allWorlds n) :=
          sumQ_perm _ hperm

/--
**Proof 2 (General Measure-Preserving Involution Theorem):**
Under *any* weighted measure $\mu$ on worlds (even non-uniform!) with $\mu(s) \ne 0$,
if there exists a $\mu$-preserving involution $\tau : \Omega \to \Omega$ that leaves $s$
invariant and swaps $r$ with $\neg r$ inside $T_s$, then
$$P_\mu(r \mid s) = 0.5.$$
-/
theorem weightedP_half_of_involution {n : Nat} (μ : World n → Q) (r s : Propn n)
    (hs : weightedMeasure μ s ≠ 0)
    (τ : World n → World n)
    (hinv : ∀ w, τ (τ w) = w)
    (hμ : ∀ w, μ (τ w) = μ w)
    (hs_inv : ∀ w, s (τ w) = s w)
    (hr_flip : ∀ w, s w = true → r (τ w) = !(r w)) :
    weightedP μ r s = 0.5 := by
  have heq_prop : (fun w => (r ∧ₗ s) (τ w)) = ((¬ₗ r) ∧ₗ s) := by
    funext w
    unfold pAnd pNot
    rw [hs_inv w]
    cases hsw : s w
    · simp
    · simp [hr_flip w hsw]
  have hsym : weightedMeasure μ (r ∧ₗ s) = weightedMeasure μ ((¬ₗ r) ∧ₗ s) := by
    rw [← heq_prop]
    exact (weightedMeasure_involution μ (r ∧ₗ s) hinv hμ).symm
  have hP_eq : weightedP μ r s = weightedP μ (¬ₗ r) s := by
    unfold weightedP
    rw [hsym]
  exact Q.eq_half_of_add_eq_one_of_eq (weightedP_add_not μ r s hs) hP_eq

/--
**Proof 2 (Elementary Proposition Given Any Independent Proposition):**
If $r = p_i$ is an elementary proposition and $s$ is *any* satisfiable proposition
independent of $r$, then
$$P(r \mid s) = 0.5.$$
-/
theorem elementary_given_independent_prob_half {n : Nat} (i : Fin n) (s : Propn n)
    (hs : 0 < truthGrounds s)
    (hind : TractarianIndependent (elem i) s) :
    P (elem i) s = 0.5 := by
  rw [← weightedP_uniform]
  have hs_ne : weightedMeasure (fun _ => (1 : Q)) s ≠ 0 := by
    rw [weightedMeasure_uniform]
    exact Q.ofNat_ne_zero hs
  have hs_inv : IndependentOfCoord s i :=
    independentOfCoord_of_tractarianIndependent_elem hind
  exact weightedP_half_of_involution (fun _ => (1 : Q)) (elem i) s hs_ne
    (flipAt i) (flipAt_involutive i) (fun _ => rfl) hs_inv
    (fun w _ => elem_flipAt_self i w)

/-- Every elementary proposition is satisfiable ($T_{p_i} > 0$). -/
theorem truthGrounds_elem_pos {n : Nat} (i : Fin n) : 0 < truthGrounds (elem i) := by
  unfold truthGrounds
  have hmem : (fun _ : Fin n => true) ∈ (allWorlds n).filter (elem i) :=
    List.mem_filter.mpr ⟨mem_allWorlds _, rfl⟩
  exact List.length_pos_of_mem hmem

/--
**Main Theorem — Wittgenstein's *Tractatus* 5.152 (Elementary Propositions):**
Any two distinct elementary propositions $r = p_i$ and $s = p_j$ ($i \ne j$) are
independent and give to one another the exact probability $0.5$:
$$P(r \mid s) = 0.5 \quad \text{and} \quad P(s \mid r) = 0.5.$$
-/
theorem independent_elementary_prob_half {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    TractarianIndependent (elem i) (elem j) ∧
    P(elem i | elem j) = 0.5 ∧
    P(elem j | elem i) = 0.5 := by
  have hind := elem_tractarianIndependent hij
  refine ⟨hind, ?_, ?_⟩
  · exact elementary_given_independent_prob_half i (elem j) (truthGrounds_elem_pos j) hind
  · exact elementary_given_independent_prob_half j (elem i) (truthGrounds_elem_pos i)
      (tractarianIndependent_symm hind)

/--
**Wittgenstein's *Tractatus* 5.152 in Direct `P(r | s) = 0.5` Form:**
Whenever `r` is an elementary proposition, `s` is satisfiable, and `r` and `s` are
independent (`TractarianIndependent r s`), we have `P(r | s) = 0.5`.
-/
theorem tractatus_5_152 {n : Nat} (r s : Propn n)
    (hr : IsElementary r)
    (hs : 0 < truthGrounds s)
    (hind : TractarianIndependent r s) :
    P(r | s) = 0.5 := by
  rcases hr with ⟨i, rfl⟩
  exact elementary_given_independent_prob_half i s hs hind

/--
**Symmetric *Tractatus* 5.152 for Two Independent Elementary Propositions:**
Whenever `r` and `s` are both elementary and independent, `P(r | s) = 0.5`
(with satisfiability of `s` derived automatically!).
-/
theorem tractatus_5_152_both_elementary {n : Nat} (r s : Propn n)
    (hr : IsElementary r)
    (hs : IsElementary s)
    (hind : TractarianIndependent r s) :
    P(r | s) = 0.5 := by
  rcases hs with ⟨j, rfl⟩
  exact tractatus_5_152 r (elem j) hr (truthGrounds_elem_pos j) hind

section ConverseInvolution

private def findPos {α : Type _} [DecidableEq α] (x : α) : List α → Option Nat
  | [] => none
  | y :: ys =>
      if x = y then some 0
      else (findPos x ys).map Nat.succ

private theorem findPos_eq_some_iff {α : Type _} [DecidableEq α] {x : α} :
    ∀ {l : List α} {k : Nat}, l.Nodup →
      (findPos x l = some k ↔ ∃ hk : k < l.length, l[k]'hk = x)
  | [], k, _ => by simp [findPos]
  | y :: ys, k, hnd => by
      have hy_not : y ∉ ys := (List.nodup_cons.mp hnd).1
      have hys_nd : ys.Nodup := (List.nodup_cons.mp hnd).2
      unfold findPos
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro hk
          subst hk
          exact ⟨Nat.zero_lt_succ _, rfl⟩
        · rintro ⟨hk, hget⟩
          cases k with
          | zero => rfl
          | succ k' =>
              have hmem : x ∈ ys := by
                rw [← hget]
                exact List.getElem_mem _
              exact absurd hmem hy_not
      · simp only [hxy, ↓reduceIte]
        constructor
        · intro h
          cases hm : findPos x ys with
          | none => simp [hm] at h
          | some k' =>
              simp [hm] at h
              subst h
              rcases (findPos_eq_some_iff hys_nd).mp hm with ⟨hk', hget⟩
              exact ⟨Nat.succ_lt_succ hk', hget⟩
        · rintro ⟨hk, hget⟩
          cases k with
          | zero => exact absurd hget.symm hxy
          | succ k' =>
              have hmem : findPos x ys = some k' :=
                (findPos_eq_some_iff hys_nd).mpr ⟨Nat.lt_of_succ_lt_succ hk, hget⟩
              simp [hmem]

private theorem findPos_eq_none_of_not_mem {α : Type _} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∉ l → findPos x l = none
  | [], _ => rfl
  | y :: ys, h => by
      have hne : x ≠ y := fun heq => h (heq ▸ List.mem_cons_self _ _)
      have h' : x ∉ ys := fun hy => h (List.mem_cons_of_mem _ hy)
      simp [findPos, hne, findPos_eq_none_of_not_mem h']

private theorem findPos_getElem {α : Type _} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (k : Nat) (hk : k < l.length) : findPos (l[k]'hk) l = some k :=
  (findPos_eq_some_iff hnd).mpr ⟨hk, rfl⟩

/--
**Exact Bi-Implication (Bottom of Page 3 of `logical_probability.pdf`):**
Under Wittgenstein's counting measure, for any propositions $r$ and $s$ (with $T_s > 0$),
$$P(r \mid s) = 0.5$$
if and only if there exists a world-level involution $\tau : \Omega \to \Omega$ that
preserves $s$ and swaps $r$ with $\neg r$ on every $s$-world.
-/
theorem prob_half_iff_exists_involution {n : Nat} (r s : Propn n) (hs : 0 < truthGrounds s) :
    P r s = 0.5 ↔
      ∃ τ : World n → World n,
        (∀ w, τ (τ w) = w) ∧
        (∀ w, s (τ w) = s w) ∧
        (∀ w, s w = true → r (τ w) = !(r w)) := by
  constructor
  · intro hp
    -- From P r s = 0.5 = 1/2, deduce T_{r∧s} = T_{(¬r)∧s}.
    have hmk : Q.mk (truthGrounds (r ∧ₗ s)) (truthGrounds s) hs = Q.mk 1 2 (by omega) := by
      rw [← Q.ofNat_div_eq_mk (truthGrounds (r ∧ₗ s)) (truthGrounds s) hs]
      change P r s = Q.mk 1 2 (by omega)
      rw [hp]
      apply Quotient.sound
      rfl
    have hcross := Q.eq_iff.mp hmk
    have hpart := truthGrounds_add_not r s
    have hlen_eq : truthGrounds (r ∧ₗ s) = truthGrounds ((¬ₗ r) ∧ₗ s) := by omega
    -- Explicitly pair the k-th (r ∧ s)-world with the k-th (¬r ∧ s)-world.
    let pos := (allWorlds n).filter (r ∧ₗ s)
    let neg := (allWorlds n).filter ((¬ₗ r) ∧ₗ s)
    have hpos_nd : pos.Nodup := (nodup_allWorlds n).filter _
    have hneg_nd : neg.Nodup := (nodup_allWorlds n).filter _
    have hlen : pos.length = neg.length := hlen_eq
    have hdisj : ∀ w, w ∈ pos → w ∉ neg := by
      intro w hp' hn'
      have h1 : (r w && s w) = true := (List.mem_filter.mp hp').2
      have h2 : (!(r w) && s w) = true := (List.mem_filter.mp hn').2
      cases hr : r w <;> cases hs' : s w <;> simp [hr, hs'] at h1 h2
    let τ : World n → World n := fun w =>
      match findPos w pos with
      | some k =>
          if hk : k < neg.length then neg[k]'hk else w
      | none =>
          match findPos w neg with
          | some k =>
              if hk : k < pos.length then pos[k]'hk else w
          | none => w
    have hτ_pos : ∀ (k : Nat) (hk : k < pos.length),
        τ (pos[k]'hk) = neg[k]'(hlen ▸ hk) := by
      intro k hk
      have hfp : findPos (pos[k]'hk) pos = some k := findPos_getElem hpos_nd k hk
      have hkn : k < neg.length := hlen ▸ hk
      dsimp only [τ]
      rw [hfp]
      simp [hkn]
    have hτ_neg : ∀ (k : Nat) (hk : k < neg.length),
        τ (neg[k]'hk) = pos[k]'(hlen.symm ▸ hk) := by
      intro k hk
      have hnot_pos : neg[k]'hk ∉ pos := fun hp' =>
        hdisj _ hp' (List.getElem_mem hk)
      have hfp : findPos (neg[k]'hk) pos = none := findPos_eq_none_of_not_mem hnot_pos
      have hfn : findPos (neg[k]'hk) neg = some k := findPos_getElem hneg_nd k hk
      have hkp : k < pos.length := hlen.symm ▸ hk
      dsimp only [τ]
      rw [hfp, hfn]
      simp [hkp]
    have hτ_other : ∀ w, w ∉ pos → w ∉ neg → τ w = w := by
      intro w hp' hn'
      dsimp only [τ]
      rw [findPos_eq_none_of_not_mem hp', findPos_eq_none_of_not_mem hn']
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro w
      by_cases hwp : w ∈ pos
      · rcases List.getElem_of_mem hwp with ⟨k, hk, rfl⟩
        rw [hτ_pos k hk, hτ_neg k (hlen ▸ hk)]
      · by_cases hwn : w ∈ neg
        · rcases List.getElem_of_mem hwn with ⟨k, hk, rfl⟩
          rw [hτ_neg k hk, hτ_pos k (hlen.symm ▸ hk)]
        · rw [hτ_other w hwp hwn, hτ_other w hwp hwn]
    · intro w
      by_cases hwp : w ∈ pos
      · rcases List.getElem_of_mem hwp with ⟨k, hk, rfl⟩
        rw [hτ_pos k hk]
        have h1 : (r (pos[k]'hk) && s (pos[k]'hk)) = true :=
          (List.mem_filter.mp (List.getElem_mem hk)).2
        have h2 : (!(r (neg[k]'(hlen ▸ hk))) && s (neg[k]'(hlen ▸ hk))) = true :=
          (List.mem_filter.mp (List.getElem_mem (hlen ▸ hk))).2
        simp only [Bool.and_eq_true] at h1 h2
        rw [h1.2, h2.2]
      · by_cases hwn : w ∈ neg
        · rcases List.getElem_of_mem hwn with ⟨k, hk, rfl⟩
          rw [hτ_neg k hk]
          have h1 : (!(r (neg[k]'hk)) && s (neg[k]'hk)) = true :=
            (List.mem_filter.mp (List.getElem_mem hk)).2
          have h2 : (r (pos[k]'(hlen.symm ▸ hk)) && s (pos[k]'(hlen.symm ▸ hk))) = true :=
            (List.mem_filter.mp (List.getElem_mem (hlen.symm ▸ hk))).2
          simp only [Bool.and_eq_true] at h1 h2
          rw [h1.2, h2.2]
        · rw [hτ_other w hwp hwn]
    · intro w hsw
      cases hrw : r w
      · have hwn : w ∈ neg := by
          apply List.mem_filter.mpr
          refine ⟨mem_allWorlds w, ?_⟩
          simp [pAnd, pNot, hrw, hsw]
        rcases List.getElem_of_mem hwn with ⟨k, hk, rfl⟩
        rw [hτ_neg k hk]
        have h2 : (r (pos[k]'(hlen.symm ▸ hk)) && s (pos[k]'(hlen.symm ▸ hk))) = true :=
          (List.mem_filter.mp (List.getElem_mem (hlen.symm ▸ hk))).2
        simp only [Bool.and_eq_true] at h2
        exact h2.1
      · have hwp : w ∈ pos := by
          apply List.mem_filter.mpr
          refine ⟨mem_allWorlds w, ?_⟩
          simp [pAnd, hrw, hsw]
        rcases List.getElem_of_mem hwp with ⟨k, hk, rfl⟩
        rw [hτ_pos k hk]
        have h2 : (!(r (neg[k]'(hlen ▸ hk))) && s (neg[k]'(hlen ▸ hk))) = true :=
          (List.mem_filter.mp (List.getElem_mem (hlen ▸ hk))).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
        exact h2.1
  · rintro ⟨τ, hinv, hs_inv, hr_flip⟩
    rw [← weightedP_uniform]
    have hs_ne : weightedMeasure (fun _ => (1 : Q)) s ≠ 0 := by
      rw [weightedMeasure_uniform]
      exact Q.ofNat_ne_zero hs
    exact weightedP_half_of_involution (fun _ => (1 : Q)) r s hs_ne
      τ hinv (fun _ => rfl) hs_inv hr_flip

end ConverseInvolution

end Proof2

/-! ## Section 5: Proof 1 — The Uphill/Downhill Theorem (Polarity-Blind Expectation) -/

section Proof1

/--
**Proof 1 (Abstract Uphill/Downhill Theorem — Polarity-Blind Expectation):**
Let `α` be any type of propositions with negation `neg : α → α` satisfying
$\neg(\neg A) = A$, and let `prob : α → Q` be *any* probability assignment
(even a wildly biased empirical one — no uniform truth-table weights required!)
satisfying only pairwise conservation:
$$P(A) + P(\neg A) = 1.$$
Then over *any* non-empty finite duplicate-free negation-closed collection `L`,
the average probability is identically `0.5`:
$$\frac{1}{|L|} \sum_{A \in L} P(A) = 0.5.$$
-/
theorem uphill_downhill_average {α : Type _}
    (neg : α → α) (prob : α → Q)
    (hinv : ∀ a, neg (neg a) = a)
    (hcomp : ∀ a, prob a + prob (neg a) = 1)
    (L : List α) (hne : L ≠ []) (hnodup : L.Nodup)
    (hclosed : ∀ a, a ∈ L → neg a ∈ L) :
    avgQ prob L = 0.5 := by
  unfold avgQ
  have hperm : (L.map neg).Perm L := perm_map_involution hnodup hinv hclosed
  have hsum_eq : sumQ prob L = sumQ (fun a => prob (neg a)) L := by
    calc
      sumQ prob L = sumQ prob (L.map neg) := (sumQ_perm prob hperm).symm
      _ = sumQ (fun a => prob (neg a)) L := sumQ_map prob neg L
  have hdouble : sumQ prob L + sumQ prob L = Q.ofNat L.length := by
    calc
      sumQ prob L + sumQ prob L
        = sumQ prob L + sumQ (fun a => prob (neg a)) L := by rw [← hsum_eq]
      _ = sumQ (fun a => prob a + prob (neg a)) L := (sumQ_add prob (fun a => prob (neg a)) L).symm
      _ = sumQ (fun _ => (1 : Q)) L := sumQ_congr (fun a _ => hcomp a)
      _ = Q.ofNat L.length := sumQ_const_one L
  have hpos : 0 < L.length := by
    cases L with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Nat.zero_lt_succ _
  exact Q.div_eq_half_of_add_self (Q.ofNat_ne_zero hpos) hdouble

/--
**Proof 1, Step 4 (The Infinite Limit $N \to \infty$):**
Along any sequence $F_0, F_1, F_2, \dots$ of non-empty negation-closed finite collections
(for instance, any ascending chain $F_0 \subseteq F_1 \subseteq \dots$), the sequence of
averages is constantly `0.5` and hence converges to `0.5` in the standard $\varepsilon$-$N$ sense.
-/
theorem uphill_downhill_limit {α : Type _}
    (neg : α → α) (prob : α → Q)
    (hinv : ∀ a, neg (neg a) = a)
    (hcomp : ∀ a, prob a + prob (neg a) = 1)
    (F : Nat → List α)
    (hne : ∀ k, F k ≠ [])
    (hnodup : ∀ k, (F k).Nodup)
    (hclosed : ∀ k a, a ∈ F k → neg a ∈ F k) :
    (∀ k, avgQ prob (F k) = 0.5) ∧
    (∀ ε : Q, (0 : Q) < ε → ∃ K, ∀ k, K ≤ k → Q.abs (avgQ prob (F k) - 0.5) < ε) := by
  have hconst : ∀ k, avgQ prob (F k) = 0.5 :=
    fun k => uphill_downhill_average neg prob hinv hcomp (F k) (hne k) (hnodup k) (hclosed k)
  refine ⟨hconst, fun ε hε => ⟨0, fun k _ => ?_⟩⟩
  rw [hconst k, Q.sub_self, Q.abs_zero]
  exact hε

/-- Negation `¬ₗ` on `Propn n` is a fixed-point-free involution. -/
theorem pNot_involutive {n : Nat} (p : Propn n) : ¬ₗ (¬ₗ p) = p := by
  funext w
  simp [pNot]

theorem pNot_fpf {n : Nat} (p : Propn n) : ¬ₗ p ≠ p := by
  intro h
  have hw := congrFun h (fun _ => false)
  simp [pNot] at hw

/--
**Instantiation of Proof 1 to Tractarian Propositions (Arbitrary Weighted Measure):**
For *any* weighted probability measure $\mu$ on $\Omega = \{0,1\}^n$ with $\mu(s) \ne 0$
(including Wittgenstein's counting measure as a special case), over *any* non-empty finite
negation-closed collection `L` of propositions independent of $s$:
1. `L` partitions into disjoint complementary pairs $\{(A_i, \neg A_i)\}_{i=1}^N$.
2. The polarity-blind expectation $\mathbb{E}_{r \in L}[P_\mu(r \mid s)]$ equals `0.5`.
-/
theorem tractarian_uphill_downhill {n : Nat} (μ : World n → Q) (s : Propn n)
    (hs : weightedMeasure μ s ≠ 0)
    (L : List (Propn n))
    (hne : L ≠ [])
    (hnodup : L.Nodup)
    (hclosed : ∀ r, r ∈ L → (¬ₗ r) ∈ L) :
    (∃ pairs : List (Propn n × Propn n),
      (∀ p ∈ pairs, p.2 = ¬ₗ p.1) ∧
      (pairs.flatMap (fun p => [p.1, p.2])).Perm L ∧
      L.length = 2 * pairs.length) ∧
    avgQ (fun r => weightedP μ r s) L = 0.5 := by
  refine ⟨exists_pair_partition_of_fpf_involution pNot_involutive pNot_fpf L hnodup hclosed, ?_⟩
  exact uphill_downhill_average pNot (fun r => weightedP μ r s)
    pNot_involutive (fun r => weightedP_add_not μ r s hs) L hne hnodup hclosed

end Proof1

/-! ## Section 6: The Hidden Bug in *Tractatus* 5.152 (Exact Counterexample & All 16 Truth-Functions) -/

section Counterexample5152

/-- Three elementary propositions $p_1, p_2, p_3$ (0-indexed as `0, 1, 2`). -/
def p₁ : Propn 3 := elem ⟨0, by omega⟩
def p₂ : Propn 3 := elem ⟨1, by omega⟩
def p₃ : Propn 3 := elem ⟨2, by omega⟩

/--
**The Hidden Bug in *Tractatus* 5.152 (Page 2 of `logical_probability.pdf`):**
Let $r = p_2 \wedge p_3$ and $s = p_1$. They share no truth-arguments, so they are
Tractarian-independent, and $s$ is satisfiable ($T_s = 4$). Yet:
- $T_{r \wedge s} = 1$,
- $P(r \mid s) = 1/4 \ne 0.5$,
- $P(\neg r \mid s) = 3/4$,
- while their complementary pair average $(P(r \mid s) + P(\neg r \mid s)) / 2 = 0.5$.
-/
theorem tractatus_5_152_counterexample :
    TractarianIndependent (p₂ ∧ₗ p₃) p₁ ∧
    truthGrounds p₁ = 4 ∧
    truthGrounds ((p₂ ∧ₗ p₃) ∧ₗ p₁) = 1 ∧
    P (p₂ ∧ₗ p₃) p₁ = (1 : Q) / 4 ∧
    P (p₂ ∧ₗ p₃) p₁ ≠ 0.5 ∧
    P (¬ₗ (p₂ ∧ₗ p₃)) p₁ = (3 : Q) / 4 ∧
    (P (p₂ ∧ₗ p₃) p₁ + P (¬ₗ (p₂ ∧ₗ p₃)) p₁) / 2 = 0.5 := by
  have hind : TractarianIndependent (p₂ ∧ₗ p₃) p₁ := by
    intro ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
        left
        intro w
        simp [pAnd, p₂, p₃, elem, flipAt]
    | 1, _ =>
        right
        intro w
        simp [p₁, elem, flipAt]
    | 2, _ =>
        right
        intro w
        simp [p₁, elem, flipAt]
  have ht1 : truthGrounds p₁ = 4 := by decide
  have ht123 : truthGrounds ((p₂ ∧ₗ p₃) ∧ₗ p₁) = 1 := by decide
  have htnot : truthGrounds ((¬ₗ (p₂ ∧ₗ p₃)) ∧ₗ p₁) = 3 := by decide
  have hp14 : P (p₂ ∧ₗ p₃) p₁ = (1 : Q) / 4 := by
    unfold P
    rw [ht123, ht1]
    rfl
  have hpne : P (p₂ ∧ₗ p₃) p₁ ≠ 0.5 := by
    rw [hp14]
    decide
  have hp34 : P (¬ₗ (p₂ ∧ₗ p₃)) p₁ = (3 : Q) / 4 := by
    unfold P
    rw [htnot, ht1]
    rfl
  have havg : (P (p₂ ∧ₗ p₃) p₁ + P (¬ₗ (p₂ ∧ₗ p₃)) p₁) / 2 = 0.5 := by
    rw [hp14, hp34]
    decide
  exact ⟨hind, ht1, ht123, hp14, hpne, hp34, havg⟩

/--
Enumerate all 16 truth-functions of $(p_2, p_3)$ (indexed by a 4-bit truth table `0..15`),
each independent of $s = p_1$.
-/
def truthFunc2 (code : Fin 16) : Propn 3 :=
  fun w =>
    let idx := (if p₂ w then 2 else 0) + (if p₃ w then 1 else 0)
    (code.val >>> idx) &&& 1 == 1

def all16Independent : List (Propn 3) :=
  (List.finRange 16).map truthFunc2

/-- Every one of the 16 truth-functions `truthFunc2 c` is Tractarian-independent of $p_1$. -/
theorem truthFunc2_independent (c : Fin 16) :
    TractarianIndependent (truthFunc2 c) p₁ := by
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
      left
      intro w
      simp [truthFunc2, p₂, p₃, elem, flipAt]
  | 1, _ =>
      right
      intro w
      simp [p₁, elem, flipAt]
  | 2, _ =>
      right
      intro w
      simp [p₁, elem, flipAt]

/--
Across all 16 truth-functions of $(p_2, p_3)$ independent of $s = p_1$:
- **Only 6** give $P(r \mid p_1) = 0.5$ (the elementary ones and balanced compounds like $p_2 \oplus p_3$).
- Yet the **average across all 16** is still identically `0.5`!
-/
theorem all16_summary :
    all16Independent.length = 16 ∧
    ((all16Independent.filter (fun r => decide (P r p₁ = 0.5))).length = 6) ∧
    avgQ (fun r => P r p₁) all16Independent = 0.5 := by
  refine ⟨by decide, by decide, by decide⟩

end Counterexample5152

end LogicalProbability
