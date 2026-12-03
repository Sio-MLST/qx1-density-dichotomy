# Supplement A: Sharper witness bounds for Theorem A

Theorem A of `paper.md` gives, for every dense target $`t`$, every modulus $`m`$ and every residue $`r`$, an explicit predecessor $`w \equiv r \pmod m`$ of $`t`$ with $`w \le (B+1)\,t\,2^{E}`$. This supplement proves two results that make the exponent $`E`$ much smaller in two natural regimes, and records the full bookkeeping of the construction around them:

* the **Single-Step Theorem** (§2): for $`\kappa = 0`$ and moduli built from the primes of $`q`$, the exponent is $`d\,m`$, linear in $`m`$;
* the **Binary Covering Lemma** (§3): the covering length $`\gamma`$, which enters Theorem A through the Chowla bound of order $`m'/\varphi(e)`$, is at most $`\lambda_H \lceil \log_2(m'+1) \rceil`$, logarithmic in $`m'`$.

Both are formalized in Lean 4.35. Nothing in `paper.md` depends on this file.

## 1. Scope and notation

### 1.1 What these bounds are, and what they are not

The bounds of Theorem A, and of this supplement, describe the **construction** used in the proof, not the true location of the least witness. The construction mostly doubles, taking an odd backward step only when it is needed for steering.

By observation, least witnesses come from taking odd backward steps (the step $`x \mapsto (x-1)/q`$) greedily, whenever they are available. To control that greedy process one would need to understand how the residues of the orbit are distributed, which is out of reach.

So the gap between proved and observed bounds is expected, and large. For $`q = 5`$, $`t = 1`$, a search of the backward tree finds predecessors in every class modulo $`5^4 = 625`$ below $`2^{22}`$. The Single-Step Theorem, the best bound proved here, gives $`2^{2500}`$. The aim of this supplement is narrower: to find out where the construction itself can be made much tighter, and to prove exactly that much.

### 1.2 Notation

Notation follows `paper.md`. Throughout, $`q \gt 1`$ is odd, $`d`$ is the order of $`2`$ modulo $`q`$, $`2^d = 1 + qu`$, $`\kappa`$ is as in `paper.md` §1, and $`H_q = \langle 2 \rangle \subseteq (\mathbb{Z}/q)^\times`$.

**The modulus.** A modulus factors as $`m = 2^\alpha m_q m'`$, where every prime of $`m_q`$ divides $`q`$ and $`\gcd(m', 2q) = 1`$. Put $`M = m_q m'`$.

**The covering length.** Let $`e`$ be the order of $`2`$ modulo $`m'`$, and let $`H = \langle 2 \rangle \subseteq (\mathbb{Z}/m')^\times`$. For $`k \ge 1`$ let
```math
A_k = \left\{ \sum_{i\lt k} q^i h_i \;:\; h_i \in H \right\} \subseteq \mathbb{Z}/m'.
```
The **covering length** $`\gamma = \gamma(q, m')`$ is the least $`k`$ with $`A_k = \mathbb{Z}/m'`$ (`paper.md`, Lemma 3).

**The parameters of Theorem A** (`paper.md` §3), which the bookkeeping below tracks:

| symbol | meaning |
| --- | --- |
| $`K`$ | least $`K \ge 0`$ with $`e_q \mid q^K`$, where $`e_q`$ is the part of $`e`$ made of primes of $`q`$ |
| $`P`$ | $`\mathrm{lcm}(dq^K, e)`$ |
| $`\widetilde{W}_0`$, $`\widetilde{Q}_0`$ | the $`q`$-adic precision $`\widetilde{W}(\alpha)`$ of the $`2`$-adic tail, and $`\widetilde{Q}_0 = \widetilde{W}_0 P`$ |
| $`s`$ | the number of backward odd steps in the chain: $`\kappa + 1`$ if $`m' = 1`$, else $`K + \kappa + \gamma + 2`$ |
| $`J_0^*`$ | the shift ceiling: $`q - 1`$ if $`\kappa = 0`$, else $`\sum_{p \mid q} (p^{\alpha_p} - 1) E_p^*`$ |
| $`B_0(a)`$ | the exponent budget of the chain: $`\kappa a`$ if $`m' = 1`$, else $`(K + \kappa + 1)a + \gamma e`$ |
| $`E^*(a)`$, $`E^{**}`$ | the final exponents, with and without (H) for $`t`$ itself |

with
```math
E^*(a) = \alpha + \widetilde{Q}_0 + \max\Bigl(\lceil \log_2(M + 1) \rceil,\; dq^K - 1 + (s - 1)J_0^* P + B_0(a) - \lfloor s \log_2 q \rfloor\Bigr),
```
```math
E^{**} = \alpha + \widetilde{Q}_0 + \max\Bigl(\lceil \log_2(M + 1) \rceil,\; dq^K - 1 + (s - 1)J_0^* P + B_0(1) + (\kappa + 1)dq - \lfloor (s + \kappa + 1)\log_2 q \rfloor\Bigr).
```

## 2. The Single-Step Theorem

**Theorem 1 (Single-Step Theorem).** Let $`\kappa = 0`$, let $`t \ge 1`$ with $`t \bmod q \in H_q`$, and let $`m \ge 1`$ be a modulus every prime factor of which divides $`q`$. Then for every $`r`$ and every $`B \ge 0`$ there is $`w \to t`$ with
```math
w \equiv r \pmod m, \qquad B < w \le (B+1)\,t\,2^{d m}.
```
Moreover $`w`$ reaches $`t`$ in a single odd step: $`q w + 1 = 2^{a} t`$ for some $`a`$.

For comparison: with $`m = m_q`$, Theorem A's exponent contains the factor $`\widetilde{Q}_0 = d\,q^{\alpha} m_q`$ together with the steering and lifting terms. Theorem 1 replaces all of these with $`d\,m`$.

**Proof.** Let $`a_0 \in \{1, \dots, d\}`$ be the exponent with $`2^{a_0} t \equiv 1 \pmod q`$, which exists because $`t \bmod q \in H_q`$. For $`k \ge 0`$ put
```math
c_k = \frac{2^{a_0 + dk}\, t - 1}{q}.
```
Each $`c_k`$ is a positive odd integer with $`q c_k + 1 = 2^{a_0 + dk} t`$, so $`c_k \to t`$ in one odd step followed by halvings.

**Step 1 (lifting the exponent).** Let $`h \ge 1`$. We claim
```math
q m \mid 2^{dh} - 1 \iff m \mid h.
```
Let $`p`$ be a prime dividing $`q`$. By `paper.md`, Lemma 1(2), $`v_p(2^{dh} - 1) = \alpha_p + \nu_p + v_p(h)`$, and $`\kappa = 0`$ means $`\nu_p = 0`$. Since every prime of $`m`$ divides $`q`$, the condition $`qm \mid 2^{dh}-1`$ reads $`\alpha_p + v_p(m) \le \alpha_p + v_p(h)`$ for every $`p \mid q`$, which says exactly that $`m \mid h`$.

**Step 2 (one period covers every class).** For $`0 \le k < k' < m`$,
```math
q\,(c_{k'} - c_k) = 2^{a_0 + dk}\, t\,\bigl(2^{d(k'-k)} - 1\bigr).
```
The factor $`2^{a_0+dk} t`$ is prime to $`qm`$, because $`t`$ is prime to $`q`$ and every prime of $`m`$ divides $`q`$. So $`c_{k'} \equiv c_k \pmod m`$ would give $`qm \mid 2^{d(k'-k)} - 1`$. By Step 1 that means $`m \mid k'-k`$, which is impossible for $`0 < k'-k < m`$. Hence $`c_0, \dots, c_{m-1}`$ are pairwise distinct mod $`m`$ and cover $`\mathbb{Z}/m`$. Choose $`k < m`$ with $`c_k \equiv r`$.

**Step 3 (the class recurs with period $`m`$).** We have $`q c_{k+m} + 1 = 2^{dm}(q c_k + 1)`$, and $`qm \mid 2^{dm} - 1`$ by Step 1. So $`q(c_{k+m} - c_k) = (2^{dm} - 1)(q c_k + 1)`$ is divisible by $`qm`$, which gives $`c_{k+m} \equiv c_k \pmod m`$. The sequence $`c_k, c_{k+m}, c_{k+2m}, \dots`$ is strictly increasing and stays in the class of $`r`$.

**Step 4 (size).** Let $`w = c_{k+mn}`$ with $`n`$ least such that $`w \gt B`$. If $`n = 0`$, then $`a_0 + dk \le d + d(m-1) = dm`$, so $`w < 2^{dm} t`$. If $`n \ge 1`$, then $`c_{k+m(n-1)} \le B`$ and
```math
q w + 1 = 2^{dm}\bigl(q\,c_{k+m(n-1)} + 1\bigr) \le 2^{dm}(qB + 1),
```
so $`w < 2^{dm}(B+1)`$. In both cases $`w \le (B+1)\,t\,2^{dm}`$. $`\square`$

**Why $`\kappa = 0`$ is needed.** If $`\kappa \ge 1`$, take a prime $`p \mid g_0 = \gcd(q, u)`$. Every $`c_k`$ satisfies $`c_k \equiv c_0 \pmod{g_0}`$, because $`q\,(c_k - c_0) = 2^{a_0} t\,(2^{dk} - 1)`$ and $`q g_0 \mid 2^d - 1`$. So one-step witnesses never cover a modulus divisible by $`p`$. Those classes need the longer chains of Theorem A.

**Why $`m' = 1`$ and $`\alpha = 0`$ are needed.** One-step witnesses for large $`k`$ all lie in the single class $`-q^{-1} \pmod{2^\alpha}`$. Modulo primes outside $`q`$, the order of $`2^d`$ is unrelated to $`m`$. In both cases the multi-step construction of Theorem A is unavoidable.

**Instances.** For $`q = 5`$ ($`d = 4`$) and $`m = 5^j`$, every class mod $`5^j`$ has a predecessor of $`t`$ below $`(B+1)\,t\,16^{m}`$. For $`q = 3`$ ($`d = 2`$) and $`m = 3^j`$, the bound is $`(B+1)\,t\,4^{m}`$.

## 3. The Binary Covering Lemma

**Theorem 2 (Binary Covering Lemma).** Let $`m' \gt 1`$ be odd with $`\gcd(m', q) = 1`$. Let $`\lambda_H \ge 1`$ be such that $`q^{\lambda_H} \in H`$, and let $`s_0`$ satisfy $`m' < 2^{s_0}`$. Then $`A_{\lambda_H s_0} = \mathbb{Z}/m'`$, and hence
```math
\gamma(q, m') \le \lambda_H\, s_0 .
```

The least such $`\lambda_H`$ is the order of $`q`$ in $`(\mathbb{Z}/m')^\times / H`$, and the least such $`s_0`$ is $`\lceil \log_2(m'+1) \rceil`$. With these choices the bound is logarithmic in $`m'`$ when $`\lambda_H`$ is small, whereas the Chowla bound in Theorem A is of order $`m'/\varphi(e)`$.

**Proof.** Fix $`c`$ with $`q^{\lambda_H} \equiv 2^c \pmod{m'}`$.

**Step 1 (exactly $`s_0`$ powers of $`2`$).** Every $`x`$ with $`1 \le x \le m'`$ is, mod $`m'`$, a sum of exactly $`s_0`$ powers of $`2`$. Its binary expansion gives between $`1`$ and $`s_0`$ powers. A term $`2^j`$ with $`j \ge 1`$ splits as $`2^{j-1} + 2^{j-1}`$, and the term $`2^0`$ splits as $`2^{e-1} + 2^{e-1} = 2^e \equiv 1`$. Each split adds one term, so the count can be raised to $`s_0`$.

**Step 2 (the target as a $`q`$-adic combination).** Given $`y \in \mathbb{Z}/m'`$, let $`c_0 \in \{1, \dots, m'\}`$ represent $`y`$ and set $`c_r = m'`$ for $`1 \le r < \lambda_H`$. Then $`y \equiv \sum_{r < \lambda_H} q^r c_r`$, since every term with $`r \ge 1`$ vanishes mod $`m'`$. By Step 1, $`c_r \equiv \sum_{u < s_0} 2^{j_{r,u}}`$, so
```math
y \equiv \sum_{u < s_0} \;\sum_{r < \lambda_H} q^r\, 2^{j_{r,u}} \pmod{m'}.
```

**Step 3 (moving blocks).** Place the $`u`$-th inner sum at positions $`u\lambda_H, \dots, u\lambda_H + \lambda_H - 1`$ by setting $`h_{r,u} = 2^{\,j_{r,u} + u(e-1)c} \in H`$. Because $`q^{\lambda_H} 2^{(e-1)c} \equiv 2^{c} 2^{(e-1)c} = 2^{ec} \equiv 1`$, we get $`q^{r + u\lambda_H} h_{r,u} \equiv q^r 2^{j_{r,u}}`$. The $`s_0`$ blocks occupy the disjoint position ranges $`[u\lambda_H, (u+1)\lambda_H)`$, which together fill $`[0, \lambda_H s_0)`$, so $`y \in A_{\lambda_H s_0}`$. $`\square`$

**Proposition 3 (any covering length may be used).** Theorem A holds with $`\gamma`$ replaced, in $`s`$, $`B_0(a)`$, $`E^*(a)`$ and $`E^{**}`$, by any $`\gamma' \ge \gamma`$.

**Proof.** $`\gamma`$ enters only through $`s`$ and $`B_0(a)`$. Raising $`\gamma`$ by $`1`$ raises $`s`$ by $`1`$ and $`B_0(a)`$ by $`e`$, so the second argument of each $`\max`$ grows by
```math
J_0^* P + e - \bigl(\lfloor (s+1)\log_2 q \rfloor - \lfloor s\log_2 q \rfloor\bigr) \ge J_0^* P + e - \lceil \log_2 q \rceil > 0,
```
since $`P \ge d \ge 2`$ and $`J_0^* \ge \lceil \log_2 q \rceil`$. (If $`\kappa = 0`$ then $`J_0^* = q - 1`$. If $`\kappa \ge 1`$ then $`J_0^* \ge \sum_{p \mid q} (p^{\alpha_p} - 1) \ge \sum_{p \mid q} \log_2 p^{\alpha_p} = \log_2 q`$.) So $`E^*(a)`$ and $`E^{**}`$ are nondecreasing in $`\gamma`$, and the bound computed with $`\gamma'`$ is at least the one computed with $`\gamma`$. $`\square`$

**Corollary 4.** If $`q^{\lambda_H} \in H`$ and $`m' < 2^{s_0}`$, then Theorem A holds with
```math
s = K + \kappa + \lambda_H s_0 + 2, \qquad B_0(a) = (K + \kappa + 1)a + \lambda_H s_0\, e.
```
If moreover $`m' = p^k`$ and $`2`$ is a primitive root mod $`p^k`$, then $`\gamma = 2`$, so $`s = K + \kappa + 4`$ and $`B_0(a) = (K + \kappa + 1)a + 2e`$.

**Proof.** The first part combines Theorem 2 with Proposition 3. For the primitive-root case, $`H`$ is the full unit group, so $`A_1 = H \ne \mathbb{Z}/p^k`$ and $`\gamma \ge 2`$. Given $`y`$, choose $`h_1 \in \{1, \dots, p-1\}`$ with $`q h_1 \not\equiv y \pmod p`$, which is possible since $`p \ge 3`$. Then $`h_1`$ and $`h_0 = y - q h_1`$ are both units, so $`y = h_0 + q h_1 \in A_2`$. $`\square`$

**Mersenne moduli.** If $`m' = 2^k - 1`$ and $`q \equiv 2^a \pmod{m'}`$, then $`e = k`$ and $`\lambda_H = 1`$, so $`\gamma \le k`$, while the Chowla bound is of order $`m'/k`$.

## 4. Bookkeeping of the construction

### 4.1 Moduli with $`m' = 1`$

**Proposition 5.** Let $`\kappa = 0`$, $`t \bmod q \in H_q`$, and $`m = 2^\alpha m_q \ge 2`$. Then Theorem A holds with
```math
E^*(1) = \alpha + d\, q^\alpha m_q + \max\bigl(\lceil \log_2(m_q + 1) \rceil,\; d - 1 - \lfloor \log_2 q \rfloor\bigr) \le d\, m^{\log_2 q} + \alpha + d.
```

**Proof.** With $`\kappa = 0`$ and $`m' = 1`$ we have $`u_q = 1`$, $`K = 0`$, $`e = 1`$, $`P = d`$, $`s = 1`$, $`B_0(1) = 0`$, $`M = m_q`$, $`\widetilde{W}_0 = q^\alpha m_q`$ and $`\widetilde{Q}_0 = d\, q^\alpha m_q`$, and `paper.md` Proposition 1 allows $`a = 1`$. Substituting into $`E^*(1)`$ gives the formula.

For the upper bound, $`\log_2 q \gt 1`$ gives $`m^{\log_2 q} = q^\alpha m_q^{\log_2 q} \ge q^\alpha m_q`$.
* If $`m_q = 1`$ (so $`\alpha \ge 1`$), both arguments of the $`\max`$ are below $`d`$.
* If $`m_q \ge 3`$, then $`m_q^{\log_2 q} - m_q \ge m_q^{1.584} - m_q \gt \tfrac12 \lceil \log_2(m_q+1) \rceil`$. Multiplying by $`d\,q^\alpha \ge 2`$ absorbs the first argument of the $`\max`$ into $`d\,m^{\log_2 q}`$, and the second is below $`d`$. $`\square`$

For $`\alpha = 0`$ the Single-Step Theorem is far sharper: the exponent is linear in $`m`$, not of order $`m^{\log_2 q}`$. For $`\alpha \gt 0`$ the factor $`q^\alpha`$ comes from the $`q`$-adic precision $`q^n m_q`$ ($`n \le \alpha`$) needed by the $`2`$-adic tail (`paper.md`, Lemma 8), and one-step witnesses cannot help, because for large $`k`$ they all lie in the single class $`-q^{-1} \pmod{2^\alpha}`$.

### 4.2 Number of steps

**Proposition 6.** Let $`w`$ be the witness constructed in `paper.md` §4 for $`(q, t, m, r, B)`$. Then $`w`$ reaches $`t`$ after at most $`T`$ steps of $`\mathrm{Col}_q`$, of which $`T_{\mathrm{odd}}`$ are odd, where:

1. If $`t`$ satisfies (H) with exponent $`a`$:
```math
T_{\mathrm{odd}} = n + s \le \alpha + s,
```
```math
T \le 2\alpha + s + \widetilde{Q}_0 + dq^K - 1 + (s-1)J_0^* P + B_0(a) + \bigl\lfloor (\alpha + 1)\log_2 q + \log_2(B + M + 1) \bigr\rfloor.
```
2. If $`t`$ does not satisfy (H) (so $`\kappa \ge 1`$):
```math
T_{\mathrm{odd}} = n + s + \kappa + 1 \le \alpha + s + \kappa + 1,
```
```math
T \le 2\alpha + s + \kappa + 1 + \widetilde{Q}_0 + dq^K - 1 + (s-1)J_0^* P + B_0(1) + (\kappa+1)dq + \bigl\lfloor (\alpha + 1)\log_2 q + \log_2(B + M + 1) \bigr\rfloor.
```

When $`m' \gt 1`$, moreover $`\alpha + s \le \log_2 m + \kappa + \gamma + 2`$.

**Proof.** The construction has four stages.
* **Tail** (`paper.md` Lemmas 7, 8). $`w \to y_s`$ follows a parity word of length $`\alpha`$ with $`n \le \alpha`$ ones. That is $`\alpha + n`$ steps, $`n`$ of them odd.
* **Backward chain** (Lemmas 9, 12, 13). Each link $`y_l \to y_{l-1}`$ satisfies $`\mathrm{Col}_q(y_l) = 2^{a_l} y_{l-1}`$ and takes $`1 + a_l`$ steps, one of them odd. In total that is $`s + \sum_l a_l`$ steps, $`s`$ of them odd.
* **Primer** (Lemma 5). $`y_0 = 2^{\lambda_0} x \to x`$ takes $`\lambda_0 \le dq^K - 1`$ halvings.
* **Alignment** (Proposition 1). In case 1, $`x = t`$. In case 2, $`\kappa + 1`$ backward odd steps, each with halving exponent at most $`dq`$.

From Lemma 5, Lemma 12 and Step 4 of `paper.md` §4,
```math
\lambda_0 + \sum_{l\lt s} a_l \le dq^K - 1 + (s-1)J_0^* P + B_0(a),
```
with $`a = 1`$ in case 2.

For the last exponent $`a_s`$, Step 5 there gives $`a_s \le \widetilde{Q}_0`$ when $`k_0 = 0`$. When $`k_0 \ge 1`$, minimality of $`k_0`$ gives $`2^{a_s - \widetilde{Q}(n)} y_{s-1} < q^{n+1}(B + M + 1)`$. In both cases
```math
a_s \le \widetilde{Q}_0 + \lfloor (\alpha+1)\log_2 q + \log_2(B+M+1) \rfloor.
```
Summing the four stages, with $`n \le \alpha`$, gives the bounds.

For the last claim, $`e_q \le e \le m'`$, and when $`K \ge 1`$ minimality of $`K`$ gives $`e_q \ge 3^K \gt 2^K`$. So $`2^{\alpha + K} \le 2^\alpha m' \le m`$, and $`\alpha + s = \alpha + K + \kappa + \gamma + 2 \le \log_2 m + \kappa + \gamma + 2`$. $`\square`$

### 4.3 Table of exponents

| moduli $`m`$ | exponent of $`2`$ in the bound | source |
| --- | --- | --- |
| all $`m`$, all $`\kappa`$ | $`E^*(a)`$, or $`E^{**}`$ when $`t`$ fails (H) | Theorem A |
| every prime of $`m`$ divides $`q`$, $`\kappa = 0`$ | $`d\,m`$ (one odd step) | Theorem 1 |
| $`m = 2^\alpha m_q`$, $`\kappa = 0`$ | $`\alpha + d\,q^\alpha m_q + \max(\lceil\log_2(m_q+1)\rceil,\, d - 1 - \lfloor\log_2 q\rfloor)`$ | Proposition 5 |
| $`q^{\lambda_H} \in H`$, $`m' < 2^{s_0}`$ | Theorem A with $`\gamma \le \lambda_H s_0`$ | Theorem 2, Corollary 4 |
| $`m' = p^k`$, $`2`$ a primitive root mod $`p^k`$ | Theorem A with $`\gamma = 2`$ | Corollary 4 |

### 4.4 Worked examples

**$`q = 5`$, $`t = 7`$** ($`\kappa = 0`$, $`d = 4`$). Here $`7 \equiv 2 \pmod 5`$, so $`t`$ satisfies (H) with $`a = 1`$. The witness $`11`$ reaches $`7`$ via $`11 \to 56 \to 28 \to 14 \to 7`$.

* $`m = 11`$, $`r = 0`$, $`B = 0`$. The least witness is $`11`$. The parameters are $`\alpha = 0`$, $`m' = M = 11`$, $`e = 10`$ ($`e_q = 5`$, $`K = 1`$), $`P = 20`$, $`\widetilde{Q}_0 = 20`$. Corollary 4 gives $`\gamma = 2`$, hence $`s = 5`$, $`J_0^* = 4`$, $`B_0(1) = 22`$, and $`\lfloor 5 \log_2 5 \rfloor = 11`$. So
```math
E^*(1) = 20 + \max(4,\; 19 + 4 \cdot 4 \cdot 20 + 22 - 11) = 370,
```
and $`w \le 7 \cdot 2^{370}`$.
* $`m = 10`$, $`r = 1`$, $`B = 0`$. The only smaller candidate, $`1`$, stays on the cycle $`1 \to 6 \to 3 \to 16 \to 8 \to 4 \to 2 \to 1`$, so the least witness is again $`11`$. Here $`\alpha = 1`$, $`m_q = 5`$, $`m' = 1`$, $`P = 4`$, $`\widetilde{W}_0 = 25`$, $`\widetilde{Q}_0 = 100`$, $`s = 1`$, $`B_0(1) = 0`$. Proposition 5 gives $`E^*(1) = 1 + 100 + \max(3, 1) = 104`$, so $`w \le 7 \cdot 2^{104}`$.

**$`q = 21`$, $`t = 53`$** ($`\kappa = 1`$, $`d = 6`$, $`u_q = 3`$, $`N_q = 63`$). Here $`(2 - 21) \cdot 53 = -1007 \equiv 1 \pmod{63}`$, so $`t`$ satisfies (H) with $`a = 1`$. Take $`m = 5`$, $`r = 0`$, $`B = 0`$. Then $`\alpha = 0`$, $`m' = M = 5`$, $`e = 4`$, $`K = 0`$, $`P = 12`$, $`\widetilde{Q}_0 = 12`$. Since $`2`$ is a primitive root mod $`5`$, $`\gamma = 2`$, so $`s = 5`$ and $`B_0(1) = 10`$; also $`\lfloor 5 \log_2 21 \rfloor = 21`$. With $`E_3^* = 7^2`$ and $`E_7^* = 3`$, the shift ceiling is $`J_0^* = 2 \cdot 49 + 6 \cdot 3 = 116`$, and
```math
E^*(1) = 12 + \max(3,\; 5 + 4 \cdot 116 \cdot 12 + 10 - 21) = 5574.
```
For composite Wieferich-type $`q`$ the shift ceiling $`J_0^*`$ grows like $`q^{\kappa+1}`$ rather than like $`q - 1`$. This is the main cost of $`\kappa \ge 1`$ in the construction.

## 5. Open questions

1. **Powers of $`2`$.** Is the exponent linear in $`m`$ for $`m = 2^\alpha`$, or for $`m = 2^\alpha m_q`$? The obstruction is the $`q`$-adic precision of the $`2`$-adic tail.
2. **Covering length in general.** Does $`\gamma(q, m') = O(\log m')`$ hold for all $`m'`$, not only when $`\lambda_H`$ is small?
3. **Wieferich-type $`q`$.** For $`\kappa \ge 1`$ and $`m`$ prime to $`g_0`$, does a linear-exponent bound like Theorem 1 hold? Its proof breaks only at the primes of $`g_0`$.
4. **The shift ceiling.** Can $`J_0^* \sim q^{\kappa+1}`$ for composite Wieferich-type $`q`$ be brought down towards $`q - 1`$, for example by coupling the CRT shifts across primes?

## 6. Lean 4.35

Theorems 1 and 2 are machine-checked in Lean 4.35 core, without Mathlib. Each depends only on the axioms `[propext, Quot.sound]` (no `Classical.choice`).

