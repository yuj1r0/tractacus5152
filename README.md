# Tractatus 5.152 in Lean 4

![Wittgenstein's Tractatus Logico-Philosophicus, Proposition 5.152 — German original alongside the Ogden–Ramsey English translation](assets/tractatus_5152.png)

A Lean 4 (`v4.16.0`) formalization of Wittgenstein's logical probability (*Tractatus Logico-Philosophicus* 5.15–5.152), resolving:

1. **The truth-table discrepancy** between the German original and its Ogden–Ramsey English translation,
2. **The epistemic misinterpretation** — why an independent proposition has probability $\frac{1}{2}$ *before anything is known about it*, and
3. **The MaxEnt & Pinsker information-theoretic foundation** — why $\frac{1}{2}$ is not a guess made despite lacking information, but the **unique zero-information ground state** ($D_{\mathrm{KL}} = 0$).

Every theorem compiles with **zero `sorry`s** and uses only standard Lean axioms (`LogicalProbability.lean` has zero external dependencies and uses only `[propext, Quot.sound]`; `Tractatus5152.lean` uses targeted Mathlib imports over $\mathbb{R}$).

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

## 2. Resolving the Truth-Table Discrepancy and the Misinterpretation

The formalization proves **both** halves of the story — why the German original holds per elementary proposition, **and** why even the broader English claim holds *before anything is known about the proposition* (the "uphill vs. downhill" symmetry).

### A. Per-Proposition Truth (German Original — World-Level Involution)

In [`LogicalProbability.lean`](LogicalProbability.lean), possible worlds form the full Cartesian product $\Omega = \{0,1\}^n$ (*Tractatus* 4.211 & 5.134). For an elementary proposition $r = p_i$ independent of a satisfiable proposition $s$:

1. The coordinate-flip map $\tau_i : \Omega \to \Omega$ flipping only $p_i$ is an involution ($\tau_i \circ \tau_i = \mathrm{id}$).
2. Because $s$ does not depend on coordinate $i$, $\tau_i$ preserves $T_s$ and bijectively swaps $T_{r \wedge s}$ with $T_{(\neg r) \wedge s}$.
3. By symmetry of the measure (*Tractatus* 5.15), $T_{r \wedge s} = T_{(\neg r) \wedge s}$, which together with $T_{r \wedge s} + T_{(\neg r) \wedge s} = T_s$ forces $P(r \mid s) = \frac{1}{2}$.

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

2. **Involution Symmetry Without Uniform Weights (`expect_bias_eq_zero_of_involution` & `tractatus_5152_strengthened`):**
   Whenever there is a weight-preserving involution $\sigma$ complementing truth probabilities ($\mu(\sigma(a)) = \mu(a)$ and $\theta(\sigma(a)) = 1 - \theta(a)$ — namely logical negation $\sigma(A) = \neg A$), every proposition's bias $+\Delta$ cancels its negation's bias $-\Delta$, forcing $\mathbb{E}_\mu[\theta - \frac{1}{2}] = 0$.
   - $\sigma$ does **not** even need to be fixed-point-free, and the underlying probabilities $\theta(a)$ can be **wildly non-uniform, biased, or compound** (no equal-weight truth-table assumption needed).
   - Consequently, even under a **deterministic** strategy picking $+1$ (`detPlus`), **before anything is known about the proposition, its probability is strictly $\frac{1}{2}$**.

3. **The Sharpness Boundary — Single Draw vs. Two Draws (`expect_twoFlipAgree` & `twoFlipAgree_eq_half_iff_all_fair`):**
   Taking **two** i.i.d. draws from the same proposition exposes the hidden bias:
   $$\mathbb{E}_\mu\big[\theta^2 + (1-\theta)^2\big] = \frac{1}{2} + 2\,\mathbb{E}_\mu\!\left[(\theta - \tfrac{1}{2})^2\right] \ge \frac{1}{2},$$
   with equality **if and only if** every proposition in the support of $\mu$ is genuinely unbiased ($\theta(a) = \frac{1}{2}$).

---

## 3. Reversing the Burden of Proof: The MaxEnt & Pinsker Bridge

That reversal of the burden of proof is the philosophical punchline of the whole construction: **$\frac{1}{2}$ isn't a guess made despite lacking information — it is the unique zero-information ground state ($D_{\mathrm{KL}} = 0$).**

Moving away from $\frac{1}{2}$ by even $\Delta = \theta - \frac{1}{2}$ strictly requires paying an information cost of at least $2\Delta^2$ nats, whether that information comes from empirical data or simply from naming a specific asymmetric slot in Wittgenstein's truth table:

| Slot / Proposition | Truth prob $\theta$ | Information cost $D_{\mathrm{KL}}(\theta \,\|\, \tfrac{1}{2})$ | Quadratic lower bound $2\Delta^2$ |
| :--- | :---: | :---: | :---: |
| Unspecified / elementary $p_2$ | $0.50$ | $0.0000\text{ nats}$ ($0.000\text{ bits}$) | $0.0000$ |
| Conjunction $p_2 \land p_3$ | $0.25$ | $0.1308\text{ nats}$ ($0.189\text{ bits}$) | $0.1250$ |
| Tautology $\top$ or contradiction $\bot$ | $1.00$ / $0.00$ | $0.6931\text{ nats}$ ($1.000\text{ bit}$) | $0.5000$ |

In [`Tractatus5152.lean`](Tractatus5152.lean), proving the single calculus inequality
$$2\left(\theta - \tfrac{1}{2}\right)^2 \le \ln 2 - H(\theta) = D_{\mathrm{KL}}\!\left(\mathrm{Bern}(\theta) \,\|\, \mathrm{Bern}(\tfrac{1}{2})\right)$$
via second-derivative convexity on $[\frac{1}{2}, 1)$ (`f''(t) = (2t - 1)² / (t(1 - t)) ≥ 0`) yields Pinsker, MaxEnt uniqueness, and the two-flip information bound all at once:

- **`tractatus_5152_strengthened`**: proves that one-shot neutrality ($P = \frac{1}{2}$) holds unconditionally under the uphill/downhill involution — even when propositions are wildly biased or tautologous — because the polarity information is hidden.
- **`binary_pinsker` & `binaryEntropy_eq_log_two_iff`**: proves $2\Delta^2 \le D_{\mathrm{KL}}(\theta \,\|\, \frac{1}{2})$ on $[0, 1]$, so $\theta = \frac{1}{2}$ is the unique maximum-entropy ($H(\theta) = \ln 2$) / zero-information ($D_{\mathrm{KL}} = 0$) state.
- **`twoFlipAgree_sub_half_le_expect_kl`**: proves that any hidden deviation leaks out on a second draw at rate $2\,\mathbb{E}[\Delta^2]$, strictly bounded above by the missing mutual information $I(X; S) = \ln 2 - \mathbb{E}[H(\theta)]$:
  $$\mathbb{E}_\mu[\mathrm{twoFlipAgree}(\theta)] - \frac{1}{2} \le \mathbb{E}_\mu\big[D_{\mathrm{KL}}(\theta \,\|\, \tfrac{1}{2})\big].$$
- **`maxEnt_iff_twoFlip_neutral`**: closes the loop — achieving maximum ensemble entropy ($\mathbb{E}[H(\theta)] = \ln 2$), zero information cost ($\mathbb{E}[D_{\mathrm{KL}}] = 0$), two-flip neutrality ($\mathbb{E}[\mathrm{twoFlipAgree}] = \frac{1}{2}$), and pointwise fairness ($\forall a,\; \theta(a) = \frac{1}{2}$) are all logically equivalent. The **only** reason a truth-table slot moves away from $\frac{1}{2}$ is that specifying the slot injects information.
- **`all16_single_half_twoFlip_and_pinsker` & `canonical_slot_information_costs`**: ties everything concretely back to the $16$ truth-functions of $(p_2, p_3)$ independent of $p_1$ — single-draw probability $= \frac{1}{2}$, two-flip agreement $= \frac{5}{8}$, and average KL information cost $\ge \frac{1}{8}$ nats (along with the exact quadratic lower bounds $0$, $\frac{1}{8}$, and $\frac{1}{2}$ for the canonical table above).

### Summary Map

| Setting | What holds | Lean theorem |
| :--- | :--- | :--- |
| **German original** (two elementary propositions) | $P(r \mid s) = P(s \mid r) = \frac{1}{2}$ per proposition | `tractatus_5_152_both_elementary` |
| **English wording, known compound** ($r = p_2 \wedge p_3,\; s = p_1$) | Independent, yet $P(r \mid s) = \frac{1}{4} \neq \frac{1}{2}$ | `tractatus_5_152_counterexample` |
| **Before anything is known about $r$** (negation-symmetric ensemble, even compound/biased) | Single-draw probability is strictly $\frac{1}{2}$ | `tractatus_5152_strengthened`, `uphill_downhill_average` |
| **Two independent draws from the same $r$** | Agreement $= \frac{1}{2} + 2\,\mathbb{E}[\Delta^2] \le \frac{1}{2} + \mathbb{E}[D_{\mathrm{KL}}]$ ($\frac{5}{8}$ on all $16$ functions) | `twoFlipAgree_sub_half_le_expect_kl`, `all16_single_half_twoFlip_and_pinsker` |
| **Zero-information ground state** | $\mathbb{E}[H(\theta)] = \ln 2 \iff \mathbb{E}[D_{\mathrm{KL}}] = 0 \iff \mathbb{E}[\mathrm{twoFlipAgree}] = \frac{1}{2} \iff \forall a,\; \theta(a) = \frac{1}{2}$ | `maxEnt_iff_twoFlip_neutral`, `expect_klFromHalf_eq_zero_iff_all_fair` |

---

## 4. Repository Contents

- [`LogicalProbability.lean`](LogicalProbability.lean) — Zero-dependency formalization of exact rationals `Q`, Tractarian possible worlds `World n := Fin n → Bool`, truth-grounds, conditional probability `P(r | s)`, world-level involution proofs (`tractatus_5_152`, `weightedP_half_of_involution`, `prob_half_iff_exists_involution`), sentence-level uphill/downhill pairing & infinite limit (`exists_pair_partition_of_fpf_involution`, `uphill_downhill_average`, `uphill_downhill_limit`), and the $n = 3$ / 16-function counterexample (`tractatus_5_152_counterexample`, `all16_summary`).
- [`Tractatus5152.lean`](Tractatus5152.lean) — Real-valued Mathlib formalization of the bilinear factorization (`match_prob_factorization`, `match_prob_eq_half_iff`), involution bias cancellation (`expect_bias_eq_zero_of_involution`, `tractatus_5152_strengthened`), two-flip sharpness boundary (`expect_twoFlipAgree`, `twoFlipAgree_ge_half`, `twoFlipAgree_eq_half_iff_all_fair`), the **MaxEnt & Pinsker Bridge** (`binaryEntropy`, `klFromHalf`, `binary_pinsker`, `binaryEntropy_eq_log_two_iff`, `twoFlipAgree_sub_half_le_expect_kl`, `maxEnt_iff_twoFlip_neutral`), and the concrete bridge to the $16$ Tractarian truth-functions (`all16_single_half_twoFlip_and_pinsker`, `canonical_slot_information_costs`).
- [`lakefile.toml`](lakefile.toml), [`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json) — Lake configuration pinned to Lean & Mathlib `v4.16.0`.
- [`assets/tractatus_5152.png`](assets/tractatus_5152.png) — Side-by-side German/English excerpt of *Tractatus* 5.152.

---

## 5. Building & Verifying

Requires Lean 4 (`v4.16.0`, managed via `elan`). Fetch the prebuilt Mathlib cache and build:

```bash
lake exe cache get
lake build
```

*(To build only the zero-dependency combinatorial core without Mathlib: `lean LogicalProbability.lean`.)*
