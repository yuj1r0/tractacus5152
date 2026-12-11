# Tractatus 5.152 in Lean 4

![Wittgenstein's Tractatus Logico-Philosophicus, Proposition 5.152 — German original alongside the Ogden–Ramsey English translation](assets/tractatus_5152.png)

A zero-dependency Lean 4 formalization of Wittgenstein's logical probability (*Tractatus Logico-Philosophicus* 5.15–5.152), resolving both the **truth-table discrepancy** between the German original and its English translation and the **epistemic question** of why an independent proposition has probability $\frac{1}{2}$ *before anything is known about it*.

Every theorem compiles in pure Lean 4 (`v4.16.0`) with **zero external dependencies**, **zero `sorry`s**, and depends only on Lean's core `[propext, Quot.sound]` axioms.

---

## 1. The Discrepancy in Wittgenstein's 5.152

Look closely at the side-by-side text of **5.152** above:

- **German original (*Logisch-Philosophische Abhandlung*):**
  > *Sätze, welche keine Wahrheitsargumente mit einander gemein haben, nennen wir von einander unabhängig.*
  > ***Zwei Elementarsätze** geben einander die Wahrscheinlichkeit $\frac{1}{2}$.*
  >
  > ("Two **elementary propositions** give one another the probability $\frac{1}{2}$.")

- **Ogden–Ramsey English translation (1922):**
  > *Propositions which have no truth-arguments in common with one another we call independent.*
  > ***Independent propositions (e.g. any two elementary propositions)** give to one another the probability $\frac{1}{2}$.*

In *Tractatus* 5.15, Wittgenstein defines conditional logical probability combinatorially over the truth table $\Omega = \{0,1\}^n$ of all $2^n$ assignments to the elementary propositions:
$$P(r \mid s) = \frac{T_{r \wedge s}}{T_s},$$
where $T_p$ is the number of truth-table rows ("truth-grounds") in which $p$ holds.

If you read the **English translation** literally for *known* compound propositions, it immediately contradicts Wittgenstein's own truth table:

- Take three elementary propositions $p_1, p_2, p_3$ ($8$ truth-table rows).
- Let $s = p_1$ and $r = p_2 \wedge p_3$.
- $r$ and $s$ share **no truth-arguments**, so they are independent by Wittgenstein's exact definition.
- Yet $T_s = 4$ and $T_{r \wedge s} = 1$, giving
  $$P(r \mid s) = \frac{1}{4} \neq \frac{1}{2}, \qquad P(\neg r \mid s) = \frac{3}{4}.$$
- Across all $16$ truth-functions of $(p_2, p_3)$ independent of $p_1$, only $6$ give $P(r \mid p_1) = \frac{1}{2}$ (the elementary propositions $p_2, p_3$, their negations, and the balanced compounds $p_2 \oplus p_3, \neg(p_2 \oplus p_3)$). The other $10$ give $0, \frac{1}{4}, \frac{3}{4},$ or $1$.

Wittgenstein's **German original** did **not** have this bug: restricting to *Elementarsätze* makes the statement strictly true per proposition. The discrepancy came from the Ogden–Ramsey English rendering expanding *"Zwei Elementarsätze"* into *"Independent propositions (e.g. any two elementary propositions)"*.

---

## 2. How This Formalization Resolves Both the Truth-Table Discrepancy and the Misinterpretation

The formalization separates and proves **both** halves of the picture — showing why the German statement holds per elementary proposition, **and** why even the broader English claim is true *before anything is known about the proposition* (the "uphill vs. downhill" symmetry).

### A. Per-Proposition Truth (German Original — World-Level Involution)

In [`LogicalProbability.lean`](LogicalProbability.lean), possible worlds form the full Cartesian product $\Omega = \{0,1\}^n$ (*Tractatus* 4.211 & 5.134). For an elementary proposition $r = p_i$ independent of a satisfiable proposition $s$:

1. The coordinate-flip map $\tau_i : \Omega \to \Omega$ flipping only $p_i$ is an involution ($\tau_i \circ \tau_i = \mathrm{id}$).
2. Because $s$ does not depend on coordinate $i$, $\tau_i$ preserves $T_s$ and bijectively swaps $T_{r \wedge s}$ with $T_{(\neg r) \wedge s}$.
3. By symmetry of the measure (*Tractatus* 5.15), $T_{r \wedge s} = T_{(\neg r) \wedge s}$, which together with $T_{r \wedge s} + T_{(\neg r) \wedge s} = T_s$ forces
   $$P(r \mid s) = \frac{1}{2}.$$

In fact, we prove the **exact bi-implication** (`prob_half_iff_exists_involution`): for any propositions $r, s$ with $T_s > 0$,
$$P(r \mid s) = \frac{1}{2} \iff \text{there exists a world-level involution } \tau \text{ preserving } T_s \text{ and swapping } r \leftrightarrow \neg r \text{ inside } T_s.$$
Once you peek inside an asymmetric compound like $p_2 \wedge p_3$, no world-space involution can pair its $1$ truth-ground with its negation's $3$ truth-grounds — explaining *exactly* why the truth-table count breaks for known asymmetric compounds.

### B. Why $p = \frac{1}{2}$ Before Anything Is Known About the Proposition (Polarity / Uphill–Downhill Symmetry)

Why does the intuition behind the broader English statement feel right anyway? Because **before anything is known about a proposition** — neither its internal compound truth-table nor its polarity ($A$ vs. $\neg A$, just like not knowing whether an unseen road goes uphill or downhill) — the negation symmetry shifts from **worlds** to **propositions**.

In [`Tractatus5152.lean`](Tractatus5152.lean), model an unknown proposition $a$ (drawn from any finite distribution $\mu$, with truth probability $\theta(a) = P(A_a \mid s)$ and signed bias $\Delta(a) = \theta(a) - \frac{1}{2}$) and an independent polarity choice $c \in \{-1, +1\}$ (drawn from $\nu$), where the probability of matching the chosen polarity is:
$$\mathrm{matchProb}(c, \theta) = \frac{1}{2} + c\left(\theta - \frac{1}{2}\right)$$
(so $\mathrm{matchProb}(+1, \theta) = \theta$ and $\mathrm{matchProb}(-1, \theta) = 1 - \theta$).

1. **Master Factorization (`match_prob_factorization` & `match_prob_eq_half_iff`):**
   $$\mathbb{E}_{\mu \times \nu}[\mathrm{matchProb}(c, \theta)] = \frac{1}{2} + \mathbb{E}_\nu[c] \cdot \mathbb{E}_\mu\!\left[\theta - \tfrac{1}{2}\right].$$
   Therefore, the probability equals $\frac{1}{2}$ **if and only if** either:
   - the polarity choice is blind ($\mathbb{E}_\nu[c] = 0$), **or**
   - the proposition ensemble is bias-balanced ($\mathbb{E}_\mu[\theta - \frac{1}{2}] = 0$).

2. **Involution Symmetry Without Uniform Weights (`expect_bias_eq_zero_of_involution` & `tractatus_5_152_strengthened`):**
   Whenever there is a weight-preserving involution $\sigma$ complementing truth probabilities ($\mu(\sigma(a)) = \mu(a)$ and $\theta(\sigma(a)) = 1 - \theta(a)$ — namely logical negation $\sigma(A) = \neg A$), every proposition's bias $+\Delta$ cancels its negation's bias $-\Delta$, forcing $\mathbb{E}_\mu[\theta - \frac{1}{2}] = 0$.
   - Crucially, $\sigma$ does **not** even need to be fixed-point-free, and the underlying probabilities $\theta(a)$ can be **wildly non-uniform or compound** (no equal-weight truth-table assumption needed!).
   - Consequently, even under a **deterministic** strategy picking $+1$ (`detPlus`), **before anything is known about the proposition, its probability is strictly $\frac{1}{2}$**.

3. **The Sharpness Boundary — Single Draw vs. Two Draws (`expect_twoFlipAgree` & `twoFlipAgree_eq_half_iff_all_fair`):**
   What still separates a genuinely elementary/fair proposition ($\theta = \frac{1}{2}$) from an unknown compound proposition whose probability only *averages* to $\frac{1}{2}$ by symmetry? Taking **two** i.i.d. draws from the same proposition:
   $$\mathbb{E}_\mu\big[\theta^2 + (1-\theta)^2\big] = \frac{1}{2} + 2\,\mathbb{E}_\mu\!\left[(\theta - \tfrac{1}{2})^2\right] \ge \frac{1}{2},$$
   with equality **if and only if** every proposition in the support of $\mu$ is genuinely unbiased ($\theta(a) = \frac{1}{2}$).

   On the $16$ truth-functions of $(p_2, p_3)$ independent of $p_1$ (`all16_single_half_but_twoFlip_five_eighths`):
   - **Single draw** (before knowing which of the $16$ propositions you have): **exactly $\frac{1}{2}$** (via `tractatus_5_152_strengthened`).
   - **Two-flip agreement**: **$\frac{5}{8} > \frac{1}{2}$**, exposing the hidden mean squared bias $2 \cdot \frac{1}{16} = \frac{1}{8}$ of the asymmetric compounds like $p_2 \wedge p_3$.

In short:
| Setting | What holds | Lean theorem |
| :--- | :--- | :--- |
| **German original** (two elementary propositions) | $P(r \mid s) = P(s \mid r) = \frac{1}{2}$ per proposition | `tractatus_5_152_both_elementary` |
| **English wording, known compound** ($r = p_2 \wedge p_3,\; s = p_1$) | Independent, yet $P(r \mid s) = \frac{1}{4} \neq \frac{1}{2}$ | `tractatus_5_152_counterexample` |
| **Before anything is known about $r$** (negation-symmetric ensemble, even compound/biased) | Single-draw probability is strictly $\frac{1}{2}$ | `tractatus_5_152_strengthened`, `uphill_downhill_average` |
| **Two independent draws from the same $r$** | Agreement $= \frac{1}{2} + 2\,\mathbb{E}[\Delta^2] = \frac{1}{2} \iff \forall a,\; \theta(a) = \frac{1}{2}$ ($\frac{5}{8}$ on all $16$ functions) | `twoFlipAgree_eq_half_iff_all_fair`, `all16_single_half_but_twoFlip_five_eighths` |

---

## 3. Repository Contents

- [`LogicalProbability.lean`](LogicalProbability.lean) — Self-contained ordered field of exact rationals `Q` (with decimal `0.5 = 1 / 2`), Tractarian possible worlds `World n := Fin n → Bool`, truth-grounds, conditional probability `P(r | s)`, world-level involution proofs (`tractatus_5_152`, `weightedP_half_of_involution`, `prob_half_iff_exists_involution`), sentence-level uphill/downhill pairing & infinite limit (`exists_pair_partition_of_fpf_involution`, `uphill_downhill_average`, `uphill_downhill_limit`), and the $n = 3$ / 16-function counterexample (`tractatus_5_152_counterexample`, `all16_summary`).
- [`Tractatus5152.lean`](Tractatus5152.lean) — Clean bilinear factorization (`match_prob_factorization`, `match_prob_eq_half_iff`), involution bias cancellation (`expect_bias_eq_zero_of_involution`, `tractatus_5_152_strengthened`), two-flip sharpness boundary (`expect_twoFlipAgree`, `twoFlipAgree_ge_half`, `twoFlipAgree_eq_half_iff_all_fair`), and the concrete bridge to the $16$ Tractarian truth-functions (`all16_single_half_but_twoFlip_five_eighths`).
- [`lakefile.toml`](lakefile.toml) & [`lean-toolchain`](lean-toolchain) — Lake configuration pinned to `leanprover/lean4:v4.16.0`.
- [`assets/tractatus_5152.png`](assets/tractatus_5152.png) — Side-by-side German/English excerpt of *Tractatus* 5.152.

---

## 4. Building & Verifying

Requires Lean 4 (`v4.16.0`, managed via `elan`). No Mathlib download is needed:

```bash
lake build
```

All main theorems in both `LogicalProbability` and `Tractatus5152` depend solely on `[propext, Quot.sound]` (not even `Classical.choice`).
