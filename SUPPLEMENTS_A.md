# Supplement A: Sharper witness bounds for Theorem A

Theorem A of `paper.md` gives, for every dense target $t$, every modulus $m$ and every residue $r$, an explicit predecessor $w \equiv r \pmod m$ of $t$ with $w \le (B+1)\,t\,2^{E}$. This supplement proves two results that make the exponent $E$ much smaller in two natural regimes:

* the **Single-Step Theorem** (§2): for $\kappa = 0$ and moduli built from the primes of $q$, the exponent is $d\,m$, linear in $m$;
* the **Binary Covering Lemma** (§3): the covering length $\gamma$, which enters Theorem A through the Chowla bound of order $m'/\varphi(e)$, is at most $\lambda_H \lceil \log_2(m'+1) \rceil$, logarithmic in $m'$.

Both are formalized in Lean 4.35 (§5). Nothing in `paper.md` depends on this file.

## 1. What these bounds are, and what they are not

The bounds of Theorem A, and of this supplement, describe the **construction** used in the proof, not the true location of the least witness. The construction mostly doubles, taking an odd backward step only when it is needed for steering. Least witnesses come from taking odd backward steps (the step $x \mapsto (x-1)/q$) greedily, whenever they are available. To control that greedy process one would need to understand how the residues of the orbit are distributed, which is of the same kind of difficulty as the Collatz conjecture itself or the normality of familiar constants. That is out of reach.

So the gap between proved and observed bounds is expected, and large. For $q = 5$, $t = 1$, a search of the backward tree finds predecessors in every class modulo $5^4 = 625$ below $2^{22}$. The Single-Step Theorem, the best bound proved here, gives $2^{2500}$. The aim of this supplement is narrower: to find out where the construction itself can be made much tighter, and to prove exactly that much.

**Notation** follows `paper.md`. $q > 1$ is odd, $d = \mathrm{ord}_q(2)$, $2^d = 1 + qu$, and $\kappa$ is as in §1 there. $H_q = \langle 2 \rangle \subseteq (\mathbb{Z}/q)^\times$. A modulus is written $m = 2^\alpha m_q m'$, where every prime of $m_q$ divides $q$ and $\gcd(m', 2q) = 1$. $e = \mathrm{ord}_{m'}(2)$ and $H = \langle 2 \rangle \subseteq (\mathbb{Z}/m')^\times$. For $k \ge 1$ let
$$A_k = \Bigl\{ \sum_{i<k} q^i h_i \;:\; h_i \in H \Bigr\} \subseteq \mathbb{Z}/m',$$
and let the **covering length** $\gamma = \gamma(q, m')$ be the least $k$ with $A_k = \mathbb{Z}/m'$ (`paper.md`, Lemma 3).

## 2. The Single-Step Theorem

**Theorem 1 (Single-Step Theorem).** *Let $\kappa = 0$, let $t \ge 1$ with $t \bmod q \in H_q$, and let $m \ge 1$ be a modulus every prime factor of which divides $q$. Then for every $r$ and every $B \ge 0$ there is $w \to t$ with*
$$w \equiv r \pmod m, \qquad B < w \le (B+1)\,t\,2^{d m}.$$
*Moreover $w$ reaches $t$ in a single odd step: $q w + 1 = 2^{a} t$ for some $a$.*

For comparison: with $m = m_q$, Theorem A's exponent contains the factor $\widetilde{Q}_0 = d\,q^{\alpha} m_q$ together with the steering and lifting terms. Theorem 1 replaces all of these with $d\,m$.

*Proof.* Let $a_0 \in \{1, \dots, d\}$ be the exponent with $2^{a_0} t \equiv 1 \pmod q$, which exists because $t \bmod q \in H_q$. For $k \ge 0$ put
$$c_k = \frac{2^{a_0 + dk}\, t - 1}{q}.$$
Each $c_k$ is a positive odd integer with $q c_k + 1 = 2^{a_0 + dk} t$, so $c_k \to t$ in one odd step followed by halvings.

*Step 1: lifting the exponent.* Let $h \ge 1$. We claim
$$q m \mid 2^{dh} - 1 \iff m \mid h.$$
Let $p$ be a prime dividing $q$. By `paper.md`, Lemma 1(2), $v_p(2^{dh} - 1) = \alpha_p + \nu_p + v_p(h)$, and $\kappa = 0$ means $\nu_p = 0$. Since every prime of $m$ divides $q$, the condition $qm \mid 2^{dh}-1$ reads $\alpha_p + v_p(m) \le \alpha_p + v_p(h)$ for every $p \mid q$, which says exactly that $m \mid h$.

*Step 2: one period covers every class.* For $0 \le k < k' < m$,
$$q\,(c_{k'} - c_k) = 2^{a_0 + dk}\, t\,\bigl(2^{d(k'-k)} - 1\bigr).$$
The factor $2^{a_0+dk} t$ is prime to $qm$, because $t$ is prime to $q$ and every prime of $m$ divides $q$. So $c_{k'} \equiv c_k \pmod m$ would give $qm \mid 2^{d(k'-k)} - 1$. By Step 1 that means $m \mid k'-k$, which is impossible for $0 < k'-k < m$. Hence $c_0, \dots, c_{m-1}$ are pairwise distinct mod $m$ and cover $\mathbb{Z}/m$. Choose $k < m$ with $c_k \equiv r$.

*Step 3: the class recurs with period $m$.* We have $q c_{k+m} + 1 = 2^{dm}(q c_k + 1)$, and $qm \mid 2^{dm} - 1$ by Step 1. So $q(c_{k+m} - c_k) = (2^{dm} - 1)(q c_k + 1)$ is divisible by $qm$, which gives $c_{k+m} \equiv c_k \pmod m$. The sequence $c_k, c_{k+m}, c_{k+2m}, \dots$ is strictly increasing and stays in the class of $r$.

*Step 4: size.* Let $w = c_{k+mn}$ with $n$ least such that $w > B$. If $n = 0$, then $a_0 + dk \le d + d(m-1) = dm$, so $w < 2^{dm} t$. If $n \ge 1$, then $c_{k+m(n-1)} \le B$ and
$$q w + 1 = 2^{dm}\bigl(q\,c_{k+m(n-1)} + 1\bigr) \le 2^{dm}(qB + 1),$$
so $w < 2^{dm}(B+1)$. In both cases $w \le (B+1)\,t\,2^{dm}$. $\square$

**Why $\kappa = 0$ is needed.** If $\kappa \ge 1$, take a prime $p \mid g_0 = \gcd(q, u)$. Every $c_k$ satisfies $c_k \equiv c_0 \pmod{g_0}$, because $q\,(c_k - c_0) = 2^{a_0} t\,(2^{dk} - 1)$ and $q g_0 \mid 2^d - 1$. So one-step witnesses never cover a modulus divisible by $p$. Those classes need the longer chains of Theorem A.

**Why $m' = 1$ and $\alpha = 0$ are needed.** One-step witnesses for large $k$ all lie in the single class $-q^{-1} \pmod{2^\alpha}$. Modulo primes outside $q$, the order of $2^d$ is unrelated to $m$. In both cases the multi-step construction of Theorem A is unavoidable.

*Instances.* For $q = 5$ ($d = 4$) and $m = 5^j$, every class mod $5^j$ has a predecessor of $t$ below $(B+1)\,t\,16^{m}$. For $q = 3$ ($d = 2$) and $m = 3^j$, the bound is $(B+1)\,t\,4^{m}$.

## 3. The Binary Covering Lemma

**Theorem 2 (Binary Covering Lemma).** *Let $m' > 1$ be odd with $\gcd(m', q) = 1$. Let $\lambda_H \ge 1$ be such that $q^{\lambda_H} \in H$, and let $s_0$ satisfy $m' < 2^{s_0}$. Then $A_{\lambda_H s_0} = \mathbb{Z}/m'$, and hence*
$$\gamma(q, m') \le \lambda_H\, s_0 .$$

The least such $\lambda_H$ is the order of $q$ in $(\mathbb{Z}/m')^\times / H$, and the least such $s_0$ is $\lceil \log_2(m'+1) \rceil$. With these choices the bound is logarithmic in $m'$ when $\lambda_H$ is small, whereas the Chowla bound in Theorem A is of order $m'/\varphi(e)$.

*Proof.* Fix $c$ with $q^{\lambda_H} \equiv 2^c \pmod{m'}$.

*Step 1: exactly $s_0$ powers of $2$.* Every $x$ with $1 \le x \le m'$ is, mod $m'$, a sum of **exactly** $s_0$ powers of $2$. Its binary expansion gives between $1$ and $s_0$ powers. A term $2^j$ with $j \ge 1$ splits as $2^{j-1} + 2^{j-1}$, and the term $2^0$ splits as $2^{e-1} + 2^{e-1} = 2^e \equiv 1$. Each split adds one term, so the count can be raised to $s_0$.

*Step 2: the target as a $q$-adic combination.* Given $y \in \mathbb{Z}/m'$, let $c_0 \in \{1, \dots, m'\}$ represent $y$ and set $c_r = m'$ for $1 \le r < \lambda_H$. Then $y \equiv \sum_{r < \lambda_H} q^r c_r$, since every term with $r \ge 1$ vanishes mod $m'$. By Step 1, $c_r \equiv \sum_{u < s_0} 2^{j_{r,u}}$, so
$$y \equiv \sum_{u < s_0} \;\sum_{r < \lambda_H} q^r\, 2^{j_{r,u}} \pmod{m'}.$$

*Step 3: moving blocks.* Write the $u$-th inner sum with its terms at positions $u\lambda_H, \dots, u\lambda_H + \lambda_H - 1$ by setting $h_{r,u} = 2^{\,j_{r,u} + u(e-1)c} \in H$. Because $q^{\lambda_H} 2^{(e-1)c} \equiv 2^{c} 2^{(e-1)c} = 2^{ec} \equiv 1$, we get $q^{r + u\lambda_H} h_{r,u} \equiv q^r 2^{j_{r,u}}$. The $s_0$ blocks occupy the disjoint position ranges $[u\lambda_H, (u+1)\lambda_H)$, which together fill $[0, \lambda_H s_0)$, so $y \in A_{\lambda_H s_0}$. $\square$

**Remarks.**
* *Primitive root.* If $m' = p^k$ and $2$ is a primitive root mod $p^k$, then $\gamma = 2$ exactly. Here $H$ consists of all units: choose a unit $h_1 \in \{1, \dots, p-1\}$ with $q h_1 \not\equiv y \pmod p$, and then $h_0 = y - q h_1$ is a unit too.
* *Mersenne moduli.* If $m' = 2^k - 1$ and $q \equiv 2^a \pmod{m'}$, then $\lambda_H = 1$ and $\gamma \le k$, while the Chowla bound is of order $m'/k$.

## 4. Further remarks (not formalized)

These follow from `paper.md` by substitution or bookkeeping. They are recorded for completeness and are not results in their own right.

* **Specialization to $m' = 1$.** With $\kappa = 0$ and $m = 2^\alpha m_q$, Theorem A's exponent becomes $\alpha + d\,q^\alpha m_q + \max(\lceil\log_2(m_q+1)\rceil,\, d - 1 - \lfloor\log_2 q\rfloor)$, which is at most $d\,m^{\log_2 q} + \alpha + d$. For $\alpha = 0$ the Single-Step Theorem is much sharper. For $\alpha > 0$ the factor $q^\alpha$ comes from the $q$-adic precision needed by the $2$-adic tail (`paper.md`, Lemma 8).
* **Step counts.** The witness of `paper.md` §4 reaches $t$ in at most $\alpha + s$ odd steps, or $\alpha + s + \kappa + 1$ when $t$ itself does not satisfy (H). The total number of steps is bounded by the sum of the halving exponents in the four stages of the construction. When $m' > 1$, $\alpha + s \le \log_2 m + \kappa + \gamma + 2$.
* **A worked comparison.** For $q = 5$, $t = 7$, $m = 11$ (where $\gamma = 2$ by the primitive-root remark), Theorem A gives $w \le 7 \cdot 2^{370}$, while the least witness is $11$.

## 5. Open questions

1. **Powers of $2$.** Is the exponent linear in $m$ for $m = 2^\alpha$, or for $m = 2^\alpha m_q$? The obstruction is the $q$-adic precision of the $2$-adic tail.
2. **Covering length in general.** Does $\gamma(q, m') = O(\log m')$ hold for all $m'$, not only when $\lambda_H$ is small?
3. **Wieferich-type $q$.** For $\kappa \ge 1$ and $m$ prime to $g_0$, does a linear-exponent bound like Theorem 1 hold? Its proof breaks only at the primes of $g_0$.

## 6. Lean 4.35

Both theorems are machine-checked in Lean 4.35 core, without Mathlib. Each depends only on the axioms `[propext, Quot.sound]` (no `Classical.choice`).

| Statement | Lean | File |
| --- | --- | --- |
| Theorem 1 | `Collatz.single_step` | `lean/Collatz/SingleStep.lean` |
| Step 1 of Theorem 1 (lifting the exponent) | `lte_forward`, `lte_period` | same |
| Theorem 2 | `Collatz.binary_cover` | `lean/Collatz/BinaryCover.lean` |
| $\gamma \le \lambda_H s_0$ for Theorem A's least covering length | `Collatz.leastCover_le` | same |

In Lean, "every prime factor of $m$ divides $q$" is stated as $m \mid q^J$ for some $J$, and "$t \bmod q \in H_q$" as $t \equiv 2^i \pmod q$ for some $i$. Theorem A in Lean is stated with the least covering length, so `leastCover_le` is all that is needed to apply Theorem 2 to it.

The earlier contents of this file have been redistributed. The corollaries of Theorem A (no congruence obstruction, infinitude, sufficiency, cycles) now follow from the Absorption Corollary in `SUPPLEMENTS_B.md`. The explicit trapped classes belong to Theorem B and are also treated in `SUPPLEMENTS_B.md`.
