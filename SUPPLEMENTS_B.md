# Supplement B: Depth, collapse and absorption for Theorem B

Theorem B of `paper.md` says that a target $`t`$ none of whose predecessors satisfies (H) has a thin backward orbit: every backward chain in $`R_q(t)`$ has at most $`\kappa`$ odd steps, and $`\lvert R_q(t) \cap [1, X] \rvert = O_q((\log X)^{\kappa+1})`$. This supplement determines how deep such a trap really is, and how the dense and trapped targets sit relative to the dynamics. It has three main results:

* the **Depth Theorem** (§2): the longest odd chain in $`R_q(t)`$ is exactly one more than the longest path from $`t`$ in the residue graph $`\mathcal{G}_q`$; the size of a trap is then governed by this local depth rather than by $`\kappa`$;
* the **Absorption Corollary** (§3): every forward orbit enters the dense targets within $`\kappa + 1`$ odd steps and never leaves them; every cycle is dense; every arithmetic progression is sufficient;
* the **Collapse Theorem** (§5): under a simple condition on $`2`$ modulo $`g_0`$, every trap has depth at most $`1`$, however large $`\kappa`$ is.

These three are formalized in Lean 4.35 (§8). Section 4 describes the residue graph near a trap, on which the Collapse Theorem rests. Section 6 treats the multipliers where the collapse fails: there traps can be arbitrarily deep, and for every $`L`$ the odd $`q`$ with a trap of depth at least $`L`$ have density $`1`$. Nothing in `paper.md` depends on this file.

## 1. Notation

Notation follows `paper.md`. Throughout, $`q \gt 1`$ is odd, $`d = \mathrm{ord}_q(2)`$, $`2^d = 1 + qu`$, $`\alpha_p = v_p(q)`$, $`\nu_p = v_p(u)`$, $`u_q = \prod_{p \mid q} p^{\nu_p}`$, $`N_q = q u_q`$, $`\kappa = \max_{p \mid q} \lceil \nu_p / \alpha_p \rceil`$, and $`H_q = \langle 2 \rangle \subseteq (\mathbb{Z}/q)^\times`$. The residue graph $`\mathcal{G}_q`$ has vertex set $`V_q`$ and edges $`z \to z'`$ whenever $`z' \equiv c_0(z) \pmod{u_q}`$; $`R_{\mathrm{core}} \subseteq V_q`$ is as in `paper.md` §1. Put
```math
g_0 = \gcd(q, u_q) = \prod_{p \mid q} p^{\min(\alpha_p,\, \nu_p)}, \qquad u_q^* = \frac{u_q}{g_0} = \prod_{p \mid q} p^{\max(0,\, \nu_p - \alpha_p)}.
```
Every prime of $`u_q^*`$ divides $`g_0`$, and $`\gcd(q/g_0,\, u_q^*) = 1`$. We call $`q`$ a **Wieferich-type multiplier** if $`g_0 \gt 1`$, equivalently $`\kappa \ge 1`$; the first ones are $`21, 39, 55, 57, 105`$. A **Wieferich prime** is a prime $`p`$ with $`p^2 \mid 2^{p-1} - 1`$; the known ones are $`1093`$ and $`3511`$.

**Targets.** By the dichotomy of `paper.md`, a target $`t \ge 1`$ is either **dense** (some element of $`R_q(t)`$ satisfies (H), and Theorem A applies) or **trapped** (none does, and Theorem B applies). By Proposition 1, $`t`$ is dense if and only if $`\mathcal{G}_q`$ has a path of length $`\kappa`$ from $`t \bmod N_q`$.

**Depth.** For a trapped target $`t`$, the **local depth** is
```math
m(t) = \begin{cases} 0 & t \bmod N_q \notin V_q, \\ L(t) + 1 & \text{otherwise,} \end{cases}
```
where $`L(t)`$ is the length of the longest path from $`t \bmod N_q`$ in $`\mathcal{G}_q`$. Since $`t`$ is trapped, $`L(t) \lt \kappa`$, so $`m(t) \le \kappa`$. The **trap depth** of $`q`$ is
```math
\kappa_{\mathrm{trap}}(q) = \max \{\, m(t) : t \text{ trapped} \,\} \le \kappa.
```
When $`\kappa \ge 1`$, the target $`t = 1`$ is trapped with $`m(1) = 1`$: here $`c_0(1) = u \equiv 0 \pmod{g_0}`$, so $`1`$ has no out-edge (Proposition 7). Hence $`\kappa_{\mathrm{trap}}(q) \ge 1`$ whenever $`\kappa \ge 1`$.

## 2. The Depth Theorem

**Theorem 1 (Depth Theorem).** Let $`t \ge 1`$ and $`n \ge 0`$. Then $`R_q(t)`$ contains a backward chain of $`n + 1`$ odd steps if and only if $`\mathcal{G}_q`$ has a path of length $`n`$ from $`t \bmod N_q`$. Consequently, for a trapped target $`t`$, the backward chains in $`R_q(t)`$ have exactly the lengths $`0, 1, \dots, m(t)`$.

**Proof.** *Chains give paths.* The proof of Theorem B(1) turns a chain $`w_{n+1} \to w_n \to \dots \to w_1 \to t`$ into the path $`t \to w_1 \to \dots \to w_n`$ of residues mod $`N_q`$.

*Paths give chains.* Let $`z_0 \to z_1 \to \dots \to z_n`$ be a path with $`z_0 \equiv t`$. We build integers $`w_1, \dots, w_n`$ with $`w_r \to w_{r-1}`$ in one odd step and $`w_r \equiv z_r \pmod{N_q}`$, from the far end inwards. Lifting class by class as in the proof of Proposition 1, $`(3) \Rightarrow (1)`$, there is at each stage a choice $`w_r = c_{j_r}(w_{r-1})`$, with $`j_r \lt q`$ by Lemma 2(2), whose residue is the prescribed $`z_r`$. Then $`w_{n+1} = c_0(w_n)`$ adds one more odd step, so the chain has $`n + 1`$ odd steps.

For a trapped target, a chain of length $`r \ge 1`$ therefore exists if and only if $`r - 1 \le L(t)`$, that is $`r \le m(t)`$. $`\square`$

The depth controls the size of a trap exactly.

**Proposition 2 (size of a trap).** Let $`t`$ be a trapped target with $`m = m(t)`$. Then
```math
\lvert R_q(t) \bmod 2^n \rvert \le (n+1)^{m+1}, \qquad \lvert R_q(t) \cap [1, X] \rvert = O_q((\log X)^{m+1}),
```
and both bounds are sharp: $`\lvert R_q(t) \cap [1, X] \rvert \ge c_1 (\log_2 X)^{m+1}`$ for large $`X`$, and $`\lvert R_q(t) \bmod 2^n \rvert \ge c_2\, n^{m+1}`$, with $`c_1, c_2 \gt 0`$ depending on $`q`$ and $`t`$.

**Proof.** The upper bounds are the proof of Theorem B(2),(3), with $`\kappa`$ replaced by $`m`$ by Theorem 1.

For the lower bounds, take the elements $`2^k t`$ if $`m = 0`$. If $`m \ge 1`$, fix $`j_1, \dots, j_L`$ as in the proof of Theorem 1, with $`L = L(t)`$, and $`j_m = 0`$. For $`(s_1, \dots, s_m, k) \in \mathbb{N}^{m+1}`$ put $`w_r = c_{j_r + q s_r}(w_{r-1})`$ and $`y = 2^k w_m`$.

* *The residues stay on the path.* We have $`c_{j + qs} - c_j = 2^{a_0 + dj}\, w\, u\, S_{qs}`$ with $`v_p(u S_{qs}) \ge \nu_p + \alpha_p`$, so $`w_r \equiv z_r \pmod{N_q}`$ for every choice of $`s_r`$.
* *The map is injective.* $`k = v_2(y)`$. Since $`t`$ is not periodic (Theorem B(3)), it occurs once on the forward orbit of $`w_m`$; the odd values before it recover $`w_m, \dots, w_1`$, then the exponents $`E_r = a_0 + d(j_r + q s_r)`$, then the $`s_r`$.
* *Counting in $`[1, X]`$.* $`E_r \le dq(s_r + 1)`$, so every tuple with $`k + dq \sum_r s_r \le \log_2(X/t) - mdq`$ is counted. There are $`\Omega((\log X)^{m+1})`$ of them.
* *Counting mod $`2^n`$.* $`q^m y = 2^{S_0} t - \sum_{r=1}^{m} q^{r-1} 2^{S_r}`$, where $`S_r = k + E_{r+1} + \dots + E_m`$ strictly decreases in $`r`$. When $`S_0 + v_2(t) \lt n`$, the residue $`y \bmod 2^n`$ determines $`S_m, \dots, S_0`$ one after another by $`2`$-adic valuations. $`\square`$

**Example.** For $`q = 21`$, the target $`t = 1`$ has $`m(1) = 1`$. Its predecessors are $`2^k`$ and $`2^k (2^{6j} - 1)/21`$. The numbers $`(2^{6j} - 1)/21 = 3 S_j`$ are divisible by $`3`$, so they have no odd predecessors, and
```math
\lvert R_{21}(1) \cap [1, X] \rvert = \tfrac{1}{12} (\log_2 X)^2 + O(\log X).
```
The ratio of the count to $`(\log_2 X)^2`$ is $`0.116`$, $`0.100`$, $`0.092`$ at $`X = 2^{40}, 2^{80}, 2^{160}`$.

**Proposition 3 (the two geometries of a trap).**
1. For every odd prime $`p`$ and every $`t \ge 1`$, the closure of $`R_q(t)`$ in $`\mathbb{Z}_p`$ contains the open set $`t\, \overline{\langle 2 \rangle}`$, so it has positive Haar measure. No odd prime-power modulus can detect a trap.
2. For a trapped target with $`m = m(t)`$, the closure of $`R_q(t)`$ in $`\mathbb{Z}_2`$ is countable, of Cantor–Bendixson rank at most $`m + 1`$.

**Proof of 2.** By Theorem 1, each $`x \in R_q(t)`$ is $`2^k w_r`$ with $`r \le m`$, where $`w_r`$ is reached from $`t`$ through halving exponents $`(E_1, \dots, E_r)`$. The admissible tuples $`(k, E_1, \dots, E_r)`$ form a subset $`A_r \subseteq \mathbb{N}^{r+1}`$; let $`K_r`$ be its closure in $`(\mathbb{N} \cup \{\infty\})^{r+1}`$, a countable compact set. The map $`(k, E) \mapsto 2^k w_r`$, with $`2^\infty = 0`$, extends continuously to $`K_r`$ because $`q`$ is a $`2`$-adic unit. So the closure of $`R_q(t)`$ lies in $`\bigcup_{r \le m} f(K_r)`$. The $`(r+2)`$-nd derived set of $`(\mathbb{N} \cup \{\infty\})^{r+1}`$ is empty, and $`(fK)^{(\beta)} \subseteq f(K^{(\beta)})`$ for $`f`$ continuous on a compact metric space. $`\square`$

## 3. The Absorption Corollary

**Corollary 4 (Absorption Corollary).** Let $`x \ge 1`$, let $`w_0`$ be the odd part of $`x`$, and let $`w_1, \dots, w_{\kappa+1}`$ be the next $`\kappa + 1`$ odd values on the forward orbit of $`x`$.

1. *(Entry.)* $`w_{\kappa+1}`$ is a dense target.
2. *(Invariance.)* If $`t`$ is dense and $`t \to y`$, then $`y`$ is dense.
3. *(Cycles.)* Every periodic $`t \ge 1`$ is dense.
4. *(Sufficiency.)* For every arithmetic progression $`a + b\mathbb{N}`$ and every bound $`B`$, the forward orbit of $`x`$ merges with the forward orbit of some $`w \equiv a \pmod b`$ with $`w \gt B`$.

**Proof.**
1. Since $`q w_r + 1 = 2^{e_{r+1}} w_{r+1}`$ with $`e_{r+1} \ge 1`$, the sequence $`(w_0, \dots, w_\kappa)`$ is a backward chain of $`\kappa + 1`$ odd steps in $`R_q(w_{\kappa+1})`$, which Theorem B(1) forbids for a trapped target.
2. A predecessor of $`t`$ satisfying (H) is also a predecessor of $`y`$.
3. By 1, the forward orbit of $`t`$ contains a dense target, which lies on the cycle and so reaches $`t`$; apply 2.
4. Apply Theorem A to $`t = w_{\kappa+1}`$ with modulus $`b`$, residue $`a`$ and bound $`B`$. $`\square`$

So the dense targets form a forward-invariant set, the trapped residues mod $`N_q`$ form a backward-closed set, and every orbit crosses from the second into the first after a bounded number of odd steps. For $`q = 3`$ the dense targets are exactly $`\{x : 3 \nmid x\}`$. The same argument as in part 1 applies to back-tracing sequences.

**Proposition 5 (back-tracing).** Every infinite back-tracing sequence $`x_0 \leftarrow x_1 \leftarrow \cdots`$ with infinitely many odd steps consists of dense targets. A back-tracing sequence from a trapped target takes at most $`\kappa`$ odd steps, so its parity vector is eventually $`0`$.

**Proof.** If some $`x_k`$ were trapped, the first $`\kappa + 1`$ odd steps after index $`k`$ would form a backward chain of length $`\kappa + 1`$ in $`R_q(x_k)`$, which Theorem B(1) forbids. $`\square`$

**Example.** For $`q = 21`$ ($`N_q = 63`$, $`\kappa = 1`$) and $`x = 3`$, the orbit runs $`3 \to 64 \to \dots \to 1 \to 22 \to 11`$, so $`w_1 = 1`$ is trapped and $`w_2 = 11`$ is dense. Indeed $`c_0(11) = 1`$, and $`37 \in R_{\mathrm{core}}`$ because $`37 \cdot (2^2 - 21) = -629 \equiv 1 \pmod{63}`$; as $`37 \equiv 1 \pmod 3`$, the edge $`11 \to 37`$ enters $`R_{\mathrm{core}}`$.

## 4. The residue graph near a trap

**Proposition 6 (successors).** Let $`z \in V_q`$ and $`r = c_0(z) \bmod u_q`$. The successors of $`z`$ depend only on $`r`$: $`z'`$ is a successor if and only if $`z' \equiv 2^{-a} \pmod q`$ and $`z' \equiv r \pmod{u_q}`$ for some $`a \in \{1, \dots, d\}`$ with $`2^{-a} \equiv r \pmod{g_0}`$. For each such **compatible** exponent $`a`$:
1. the values of $`c_0(z') \bmod u_q`$ over the $`g_0`$ solutions $`z'`$ are exactly the $`g_0`$ lifts of one class modulo $`u_q^*`$;
2. writing $`q = p^{\alpha_p} q'_p`$, that class is given at each $`p \mid u_q^*`$ by
```math
c_0(z') \equiv (q'_p)^{-1} \cdot \frac{2^a r - 1}{p^{\alpha_p}} \pmod{p^{\nu_p - \alpha_p}}.
```

**Proof.** The two congruences are compatible exactly modulo $`\gcd(q, u_q) = g_0`$, and two solutions differ by a multiple of $`\mathrm{lcm}(q, u_q) = N_q / g_0`$. Shifting $`z'`$ by $`k N_q / g_0`$ shifts $`c_0(z')`$ by $`2^a k\, u_q^*`$, which runs over the multiples of $`u_q^*`$ modulo $`u_q`$. Part 2 is $`c_0 = (2^a z' - 1)/q`$ read modulo $`p^{\nu_p - \alpha_p}`$, using $`z' \equiv r \pmod{p^{\nu_p}}`$. $`\square`$

In particular, whether $`z`$ has a path of length $`\ell`$ depends only on $`c_0(z) \bmod u_q`$, and only $`a`$ modulo $`\mathrm{ord}_{\mathrm{lcm}(g_0, u_q)}(2)`$ matters. Computing $`\kappa_{\mathrm{trap}}(q)`$ therefore never requires the $`N_q`$ vertices of $`\mathcal{G}_q`$, only about $`u_q \cdot \mathrm{ord}_{\mathrm{lcm}(g_0, u_q)}(2)`$ checks.

Let $`\mathcal{T}_q \subseteq \mathbb{Z}/N_q`$ be the trapped residues and $`\delta_{\mathrm{dense}}(q) = 1 - \lvert \mathcal{T}_q \rvert / N_q`$.

**Proposition 7 (out-degree and density).**
1. A vertex $`z \in V_q`$ has an out-edge if and only if $`c_0(z) \bmod g_0 \in H_q \bmod g_0`$.
2. $`\delta_{\mathrm{dense}}(q) \le \dfrac{d}{q} \cdot \dfrac{\lvert H_q \bmod g_0 \rvert}{g_0} \le \dfrac{d}{q} \cdot \dfrac{\varphi(g_0)}{g_0}`$.

**Proof.** Part 1 is the compatibility condition of Proposition 6. For part 2, along a fibre $`z_0 + qj`$ the value $`c_0 = c_0(z_0) + 2^{a_0} j`$ runs over all of $`\mathbb{Z}/u_q`$; moreover $`\lvert V_q \rvert / N_q = d/q`$, and every dense vertex has an out-edge when $`\kappa \ge 1`$. $`\square`$

For $`q = 301 = 7 \cdot 43`$ ($`d = 42`$, $`g_0 = u_q = 7`$, $`H_q \bmod 7 = \{1, 2, 4\}`$), part 1 marks $`168`$ of the $`294`$ classes of $`V_{301}`$ as having no out-edge.

**Proposition 8 (the image of $`R_q(1)`$ modulo $`2^d - 1`$).** Suppose $`g_0 \gt 1`$ and let $`T_u = \{x : u \mid x\} \cup \{x : x \bmod (2^d - 1) \in \langle 2 \rangle\}`$. Then $`R_q(1) \subseteq T_u`$, and $`R_q(1) \bmod (2^d - 1) = T_u \bmod (2^d - 1)`$, a set of exactly $`d + q`$ classes.

**Proof.** *Backward closure.* Since $`g_0 \mid u`$ and $`g_0 \mid qx`$, we have $`u \nmid qx + 1`$. So $`qx + 1 \equiv 2^i \pmod{qu}`$, which forces $`d \mid i`$ and hence $`u \mid x`$. *Counting.* The $`d`$ powers of $`2`$ are prime to $`u`$, so they are disjoint from the $`q`$ multiples of $`u`$. All are attained: the former by the $`2^i`$, the latter by $`(2^{dj} - 1)/q = u S_j`$ for $`1 \le j \le q`$, since $`S_j \bmod q`$ is a bijection by Lemma 2(2). $`\square`$

## 5. The Collapse Theorem

Let $`o \ge 1`$ with $`g_0 \mid 2^o - 1`$, for instance $`o = \mathrm{ord}_{g_0}(2)`$.

**Theorem 9 (Collapse Theorem).** If
```math
\gcd\!\left( \frac{2^o - 1}{g_0},\; u_q^* \right) = 1,
```
then every trapped target $`t`$ has $`m(t) \le 1`$: no backward chain in $`R_q(t)`$ has two odd steps. Hence $`\kappa_{\mathrm{trap}}(q) \le 1`$, with equality when $`\kappa \ge 1`$.

The condition is local. For $`p \mid u_q^*`$ put $`\delta_p = v_p(2^o - 1) - \alpha_p \ge 0`$. Since $`v_p(g_0) = \alpha_p`$ for such $`p`$, the condition says exactly that $`\delta_p = 0`$ for every $`p \mid u_q^*`$. Among the exponents $`o`$ with $`g_0 \mid 2^o - 1`$, the order $`\mathrm{ord}_{g_0}(2)`$ gives the weakest condition. When $`u_q^* = 1`$ the condition is empty.

**Proof.** Let $`t`$ be a target with a path $`t \to z_1`$ of length $`1`$. We show that $`t`$ is dense, which proves $`m(t) \le 1`$ for trapped $`t`$ by Theorem 1. Put $`h = 2^o`$.

*Step 1 (lifting the exponent).* If $`u_q \mid h^n - 1`$ with $`n \ge 1`$, then $`u_q^* \mid n`$. Indeed, let $`p \mid u_q^*`$. Then $`p`$ is odd, $`p \mid g_0 \mid h - 1`$, and $`v_p(h - 1) = v_p(g_0)`$ by the hypothesis. By `paper.md`, Lemma 1(2),
```math
v_p(h^n - 1) = v_p(g_0) + v_p(n),
```
while $`v_p(u_q) = v_p(g_0) + v_p(u_q^*)`$. So $`v_p(u_q^*) \le v_p(n)`$ for every $`p`$, that is $`u_q^* \mid n`$.

*Step 2 (the powers of $`h`$ fill the classes $`\equiv 1 \bmod g_0`$).* Let $`\rho`$ be a unit mod $`u_q`$ with $`\rho \equiv 1 \pmod{g_0}`$. The $`u_q^*`$ values $`\rho h^s \bmod u_q`$, for $`0 \le s \lt u_q^*`$, are $`\equiv 1 \pmod{g_0}`$, and they are distinct: $`\rho h^{s} \equiv \rho h^{s'}`$ with $`s \lt s'`$ gives $`u_q \mid h^{s'-s} - 1`$, so $`u_q^* \mid s' - s`$ by Step 1, which is impossible. There are exactly $`u_q^*`$ classes mod $`u_q`$ that are $`\equiv 1 \pmod{g_0}`$, so every one of them is some $`\rho h^s`$.

*Step 3 (a successor with any $`c_0`$).* Let $`a_1 = a_0(z_1)`$ and $`\rho = 2^{a_1} z_1`$. Since $`z_1 \equiv c_0(t) \pmod{u_q}`$ and $`2^{a_1} z_1 \equiv 1 \pmod q`$, $`\rho`$ is a unit mod $`u_q`$ with $`\rho \equiv 1 \pmod{g_0}`$. Fix any $`Y`$. The class $`qY + 1`$ is $`\equiv 1 \pmod{g_0}`$, so by Step 2 there is $`s`$ with $`2^{a_1 + so} z_1 \equiv qY + 1 \pmod{u_q}`$. Let $`a \in \{1, \dots, d\}`$ with $`a \equiv a_1 + so \pmod d`$, and put
```math
z' = 2^{a(d-1)} (qY + 1).
```
Then $`z' \equiv 2^{-a} \pmod q`$, so $`z' \in V_q`$ with $`a_0(z') = a`$; next, $`z' \equiv 2^{-a} \cdot 2^{a} z_1 \equiv c_0(t) \pmod{u_q}`$, so $`t \to z'`$ is an edge; and $`2^a z' \equiv qY + 1 \pmod{N_q}`$ gives $`c_0(z') \equiv Y \pmod{u_q}`$.

*Step 4.* Take $`Y = c_1`$, the vertex of $`R_{\mathrm{core}}`$ with a self-loop (`paper.md`, proof of Proposition 1). Then $`t \to z' \to c_1 \to c_1 \to \cdots`$ is a path of length $`\kappa`$ from $`t`$, so $`t`$ is dense. $`\square`$

**Examples.** The condition holds whenever $`u_q`$ is a power of a single non-Wieferich prime $`p`$: then $`g_0 = p^{\alpha}`$, $`o = \mathrm{ord}_{p^\alpha}(2)`$ and $`v_p(2^o - 1) = \alpha`$. It also holds for $`q = 2715, 3135, 4065`$ ($`g_0 = 15`$, $`2^4 - 1 = 15`$) and for $`q = 4137`$ ($`g_0 = 21`$, $`u_q^* = 7`$, $`(2^6 - 1)/21 = 3`$). For $`q = 57, 111, 219, 285`$ ($`u_q = 9`$, $`\kappa = 2`$) and $`q = 489`$ ($`u_q = 81`$, $`\kappa = 4`$) it gives $`\kappa_{\mathrm{trap}} = 1`$, with $`\delta_{\mathrm{dense}}(57) = 4/19`$ and $`\delta_{\mathrm{dense}}(489) = 36/163`$.

When the condition fails at a single prime, the same argument, run step by step, bounds how long the obstruction can last.

**Proposition 10 (locking bound).** Suppose $`u_q^* = p^{\nu - \alpha}`$ is a power of a single prime $`p`$, with $`\alpha = \alpha_p`$, $`\nu = \nu_p`$, and $`\delta = \delta_p`$ as above. Put $`M_1 = \min(\delta,\, \nu - \alpha)`$. Then
```math
\kappa_{\mathrm{trap}}(q) \le 1 + \left\lceil \frac{M_1}{\alpha} \right\rceil.
```

**Proof.** Put $`M_l = \max(0,\, M_1 - (l - 1)\alpha)`$ and $`L^* = 1 + \lceil M_1/\alpha \rceil`$, the first $`l`$ with $`M_l = 0`$. Suppose $`z_0`$ has a path $`z_0 \to z_1 \to \dots \to z_{L^*}`$. We show by induction that the values of $`c_0`$ at vertices reachable from $`z_0`$ in $`l`$ steps include the whole set
```math
S_l = \{\, r \bmod u_q : r \equiv c_0(z_l) \pmod{p^{M_l}} \,\}.
```
*The case $`l = 1`$.* The exponents $`a_0(z_1) + so`$ are all compatible. By Lemma 1(2) with $`v_p(2^o - 1) = \alpha + \delta`$, two of them change $`c_0`$ by an element of valuation $`\min(\nu - \alpha,\, \delta + v_p(s - s'))`$ modulo $`p^{\nu - \alpha}`$. So the values are $`\equiv c_0(z_1) \pmod{p^{M_1}}`$, and $`0 \le s \lt p^{\nu - \alpha - M_1}`$ fills that class modulo $`u_q^*`$. The $`g_0`$ lifts of Proposition 6(1) then fill $`S_1`$.

*From $`l`$ to $`l + 1`$.* Let $`B = \max(M_l, \alpha) \le \nu - 1`$ and, for $`0 \le j \lt p^{\nu - B}`$, let $`r^{(j)} \equiv c_0(z_l) + j p^B \pmod{p^\nu}`$, unchanged at the other primes of $`u_q`$.
* Since $`B \ge M_l`$, each $`r^{(j)}`$ lies in $`S_l`$, so some vertex reached in $`l`$ steps has $`c_0 = r^{(j)}`$.
* Since $`B \ge \alpha`$ and the $`p`$-part of $`g_0`$ is $`p^\alpha`$, each $`r^{(j)}`$ is $`\equiv c_0(z_l) \pmod{g_0}`$, so the exponent $`a_0(z_{l+1})`$ stays compatible.
* By Proposition 6(2), the resulting successors have $`c_0 - c_0(z_{l+1}) \equiv (q'_p)^{-1} 2^{a_0(z_{l+1})}\, j\, p^{B - \alpha} \pmod{p^{\nu - \alpha}}`$, and $`B - \alpha = M_{l+1}`$. These fill the class modulo $`p^{M_{l+1}}`$, and the lifts fill $`S_{l+1}`$.

At $`l = L^*`$ we get $`S_{L^*} = \mathbb{Z}/u_q`$, so some vertex reached in $`L^*`$ steps has an edge to $`c_1`$, and $`z_0`$ is dense. Hence a trapped vertex has $`L \le L^* - 1`$, that is $`m \le L^*`$. $`\square`$

For $`\delta = 0`$ this is the Collapse Theorem in the single-prime case. On three of the multipliers of §6.4 the bound is attained:

| $`q`$ | $`\delta_3`$ | $`\nu_3 - \alpha_3`$ | bound | $`\kappa_{\mathrm{trap}}`$ |
| --- | --- | --- | --- | --- |
| 7959 | 1 | 2 | 2 | 2 |
| 10887 | 2 | 1 | 2 | 2 |
| 11571 | 1 | 1 | 2 | 2 |

## 6. Deep traps

When the condition of Theorem 9 fails, traps can be deeper than $`1`$. This section shows that they can be arbitrarily deep, and that for almost every $`q`$ they are.

### 6.1 Prime chains

For distinct odd primes $`p_0, \dots, p_{i-1}`$ put
```math
E_i(p_0, \dots, p_{i-1}) = \operatorname{lcm}_{0 \le j \lt i}\ \mathrm{ord}_{p_j^{\,i+2-j}}(2).
```
A **prime chain of length $`L \ge 1`$ in $`q`$** consists of distinct odd primes $`p_0, \dots, p_{L-1}`$ and a prime $`r`$, all dividing $`q`$, such that
1. $`p_j \parallel q`$ for every $`j`$;
2. $`E_i(p_0, \dots, p_{i-1}) \mid \mathrm{ord}_{p_i}(2)`$ for $`1 \le i \le L - 1`$;
3. $`p_{L-1} \mid \mathrm{ord}_r(2)`$.

**Lemma 11 (chain lemma).** If $`q`$ contains a prime chain of length $`L`$, then $`q`$ has a trapped target $`t`$ with $`m(t) = L`$, and $`\kappa \ge L`$. In particular $`\kappa_{\mathrm{trap}}(q) \ge L`$.

**Proof.** *Valuations.* Every $`\mathrm{ord}_{p^\alpha}(2)`$ with $`p^\alpha \parallel q`$ divides $`d`$. By condition 2 with $`i = L - 1`$, $`\mathrm{ord}_{p_j^{\,L+1-j}}(2) \mid d`$ for $`j \le L - 2`$, so $`v_{p_j}(2^d - 1) \ge L + 1 - j`$; as $`\alpha_{p_j} = 1`$, this says $`\nu_{p_j} \ge L - j`$. By condition 3, $`p_{L-1} \mid d`$, and $`\mathrm{ord}_{p_{L-1}}(2) \mid d`$ is prime to $`p_{L-1}`$, so Lemma 1(2) gives $`\nu_{p_{L-1}} \ge 1`$. Hence
```math
p_j^{\,L-j} \mid u_q, \qquad p_j \mid g_0 \qquad (0 \le j \le L-1), \qquad \kappa \ge \nu_{p_0} \ge L.
```
*The target.* Let $`\sigma_k = 1 + q + \dots + q^{k-1}`$, so that $`\sigma_0 = 0`$, $`\sigma_k \equiv 1 \pmod q`$ for $`k \ge 1`$, and $`\sigma_k - 1 = q\,\sigma_{k-1}`$. Since $`2^d \equiv 1 \pmod{u_q}`$, we may choose $`t = 1 + qj`$ with $`c_0(t) = u + 2^d j \equiv \sigma_{L-1} \pmod{u_q}`$. Then $`t \in V_q`$ and $`a_0(t) = d`$.

*Every path from $`t`$ has length at most $`L - 1`$.* Let $`t = z_0 \to z_1 \to \cdots`$ be a path, with $`a_r = a_0(z_r)`$. We show by induction on $`r \le L - 1`$ that
```math
c_0(z_r) \equiv \sigma_{L-1-r} \pmod{p_j^{\,L-r-j}} \qquad (0 \le j \le L - 1 - r).
```
For $`r = 0`$ this is the choice of $`t`$. Suppose it holds for $`r - 1`$, and put $`i = L - r \ge 1`$. Then $`c_0(z_{r-1}) \equiv \sigma_i \equiv 1 \pmod{p_i}`$, and $`p_i \mid g_0`$, so compatibility of the edge $`z_{r-1} \to z_r`$ gives $`2^{a_r} \equiv 1 \pmod{p_i}`$. So $`\mathrm{ord}_{p_i}(2) \mid a_r`$, hence $`E_i \mid a_r`$, hence $`2^{a_r} \equiv 1 \pmod{p_j^{\,i+2-j}}`$ for every $`j \lt i`$. Since $`z_r \equiv c_0(z_{r-1}) \equiv \sigma_i \pmod{p_j^{\,i+1-j}}`$,
```math
q\, c_0(z_r) = 2^{a_r} z_r - 1 \equiv \sigma_i - 1 = q\,\sigma_{i-1} \pmod{p_j^{\,i+1-j}},
```
and dividing by $`q`$, which $`p_j`$ divides exactly once, gives the claim for $`r`$. At $`r = L - 1`$ the claim reads $`c_0(z_{L-1}) \equiv \sigma_0 = 0 \pmod{p_0}`$. As $`p_0 \mid g_0`$ and $`0`$ is not a unit, $`z_{L-1}`$ has no out-edge (Proposition 7).

*Some path has length $`L - 1`$.* Put $`z_0 = t`$ and $`z_r \equiv \sigma_{L-r} \pmod{N_q}`$ for $`1 \le r \le L - 1`$. Each $`z_r \equiv 1 \pmod q`$, so $`z_r \in V_q`$ with $`a_0(z_r) = d`$. Since $`N_q \mid 2^d - 1`$,
```math
q\, c_0(z_r) = 2^d z_r - 1 \equiv \sigma_{L-r} - 1 = q\,\sigma_{L-1-r} \pmod{N_q},
```
so $`c_0(z_r) \equiv \sigma_{L-1-r} \pmod{u_q}`$ for $`1 \le r \le L-1`$, and the same holds for $`r = 0`$ by the choice of $`t`$. Hence $`z_{r+1} \equiv \sigma_{L-1-r} \equiv c_0(z_r) \pmod{u_q}`$, and $`z_0 \to z_1 \to \dots \to z_{L-1}`$ is a path.

So $`L(t) = L - 1 \lt \kappa`$. By Proposition 1, $`t`$ is trapped, and $`m(t) = L`$. $`\square`$

### 6.2 Every depth occurs

**Theorem 12 (every depth occurs).** For every $`L \ge 1`$ there is a squarefree $`q`$ with a trapped target of depth exactly $`L`$.

**Proof.** Let $`p_0 = 3`$. For $`1 \le i \le L - 1`$ let $`E_i = E_i(p_0, \dots, p_{i-1})`$ and let $`p_i`$ be a primitive prime divisor of $`2^{E_i} - 1`$, so that $`\mathrm{ord}_{p_i}(2) = E_i`$. It exists by Zsigmondy's theorem, since $`E_i \ge \mathrm{ord}_{27}(2) = 18`$. Inductively $`v_3(E_i) = i + 1`$: the term $`\mathrm{ord}_{3^{i+2}}(2) = 2 \cdot 3^{i+1}`$ has $`v_3 = i + 1`$, and for $`1 \le j \lt i`$ the term $`\mathrm{ord}_{p_j^{\,i+2-j}}(2)`$ divides $`E_j\, p_j^{\,i+1-j}`$, which has $`v_3 = j + 1 \le i`$. So the orders $`2, E_1, \dots, E_{L-1}`$ are distinct, and so are the primes. Finally let $`r`$ be a prime factor of $`2^{p_{L-1}} - 1`$ (for $`L = 1`$, of $`2^3 - 1`$); its order is the odd prime $`p_{L-1}`$, which differs from every even $`E_j`$ and from $`2`$, so $`r`$ is a new prime. Then $`q = p_0 p_1 \cdots p_{L-1}\, r`$ is squarefree and contains a prime chain of length $`L`$. Apply Lemma 11. $`\square`$

For $`L = 1`$ this gives $`q = 3 \cdot 7 = 21`$. For $`L = 3`$ it gives $`q = 3 \cdot 19 \cdot p_2 \cdot r`$ with $`p_2`$ a primitive prime divisor of $`2^{19494} - 1`$, where $`19494 = 2 \cdot 3^3 \cdot 19^2`$.

### 6.3 Deep traps are typical

Densities below are natural densities within the odd integers.

**Lemma 13.** For every $`E \ge 1`$, the primes $`r`$ with $`E \mid \mathrm{ord}_r(2)`$ have positive density among the primes. In particular the sum of their reciprocals diverges.

**Proof.** Write $`e = v_2(E)`$. Call a prime $`r \nmid 2E`$ *good* if
1. for every odd prime $`\ell \mid E`$: $`v_\ell(r - 1) = v_\ell(E)`$, and $`2`$ is not an $`\ell`$-th power mod $`r`$;
2. if $`e \ge 1`$: $`v_2(r - 1) = e + 2`$, and $`2`$ is not a fourth power mod $`r`$.

A good prime has $`E \mid \mathrm{ord}_r(2)`$. Write $`2 \equiv g^k \pmod r`$ with $`g`$ a primitive root; then $`(r-1)/\mathrm{ord}_r(2) = \gcd(k, r - 1)`$. For odd $`\ell \mid E`$, condition 1 says $`\ell \nmid k`$, so $`v_\ell(\mathrm{ord}_r(2)) = v_\ell(r-1) = v_\ell(E)`$. If $`e \ge 1`$, then $`r \equiv 1 \pmod 8`$, so $`2`$ is a square and $`k`$ is even; not a fourth power means $`v_2(\gcd(k, r-1)) = 1`$, so $`v_2(\mathrm{ord}_r(2)) = e + 1`$.

Good primes have positive density by Chebotarev's theorem. Let $`M = 2^{e+3} \prod_{\ell \mid E,\ \ell \text{ odd}} \ell^{\,v_\ell(E)+1}`$, $`F = \mathbb{Q}(\zeta_M)`$, and $`K = F(2^{1/4}, 2^{1/\ell} : \ell \mid E \text{ odd})`$, a Galois extension of $`\mathbb{Q}`$. The congruence conditions on $`r`$ concern $`r \bmod M`$, that is the restriction of $`\mathrm{Frob}_r`$ to $`F`$. Given them, $`r \equiv 1 \pmod{8\ell}`$, so $`2`$ is a fourth (resp. $`\ell`$-th) power mod $`r`$ exactly when $`r`$ splits completely in $`\mathbb{Q}(i, 2^{1/4})`$ (resp. $`\mathbb{Q}(\zeta_\ell, 2^{1/\ell})`$), that is when $`\mathrm{Frob}_r`$ fixes $`2^{1/4}`$ (resp. $`2^{1/\ell}`$). So the good primes are the unramified $`r`$ whose Frobenius lies in a certain union $`C`$ of conjugacy classes of $`\mathrm{Gal}(K/\mathbb{Q})`$, and it suffices to show $`C \ne \varnothing`$.

Choose $`a \in (\mathbb{Z}/M)^\times`$ with $`v_\ell(a - 1) = v_\ell(E)`$ for odd $`\ell \mid E`$ and $`a \equiv 1 + 2^{e+2} \pmod{2^{e+3}}`$ (or $`a \equiv 1 \pmod 8`$ if $`e = 0`$), and let $`\sigma_0 \in \mathrm{Gal}(K/\mathbb{Q})`$ restrict to $`a`$ on $`F`$. Since $`\sqrt 2 \in F`$, $`\zeta_\ell \in F`$, and the fields $`\mathbb{Q}(2^{1/4})`$, $`\mathbb{Q}(2^{1/\ell})`$ are not normal over $`\mathbb{Q}`$, hence not contained in the abelian field $`F`$, we have $`[F(2^{1/4}) : F] = 2`$ and $`[F(2^{1/\ell}) : F] = \ell`$. These degrees are pairwise coprime, so $`\mathrm{Gal}(K/F)`$ is the product of the groups $`\mathrm{Gal}(F(2^{1/4})/F) = \{2^{1/4} \mapsto \pm 2^{1/4}\}`$ and $`\mathrm{Gal}(F(2^{1/\ell})/F) = \{2^{1/\ell} \mapsto \zeta_\ell^{\,k} 2^{1/\ell}\}`$, acting independently. As $`a \equiv 1 \pmod{8\ell}`$, $`\sigma_0`$ fixes $`\sqrt 2`$ and $`\zeta_\ell`$, so $`\sigma_0(2^{1/4}) = \pm 2^{1/4}`$ and $`\sigma_0(2^{1/\ell}) = \zeta_\ell^{\,c_\ell} 2^{1/\ell}`$. Composing $`\sigma_0`$ with a suitable $`\tau \in \mathrm{Gal}(K/F)`$ gives $`\sigma = \sigma_0 \tau`$ restricting to $`a`$ on $`F`$ and moving $`2^{1/4}`$ (if $`e \ge 1`$) and every $`2^{1/\ell}`$. Then $`\sigma \in C`$. $`\square`$

**Lemma 14.** Let $`T`$ be a finite set of odd primes. The odd $`q`$ such that no $`p \in T`$ divides $`q`$ exactly once have density
```math
\prod_{p \in T} \Bigl( 1 - \frac{p - 1}{p^2} \Bigr) \le \exp\Bigl( -\frac12 \sum_{p \in T} \frac1p \Bigr).
```

**Proof.** The condition depends on $`q`$ modulo $`2 \prod_{p \in T} p^2`$. Modulo $`p^2`$, a proportion $`(p-1)/p^2`$ of residues is divisible by $`p`$ exactly once, and by the Chinese remainder theorem the conditions at different $`p`$ and at $`2`$ are independent. The bound uses $`1 - x \le e^{-x}`$ and $`(p-1)/p^2 \ge 1/(2p)`$. $`\square`$

**Theorem 15 (deep traps are typical).** For every $`L \ge 1`$, the odd $`q`$ with $`\kappa_{\mathrm{trap}}(q) \ge L`$ have density $`1`$. So do the odd $`q`$ with $`\kappa \ge L`$, and in particular the Wieferich-type multipliers.

**Proof.** Fix $`\varepsilon \gt 0`$. We choose finite, pairwise disjoint sets $`S_0, S_1, \dots, S_{L-1}, S_L`$ of odd primes, one after another.

* $`S_0`$: a finite set of odd primes with $`\sum_{p \in S_0} 1/p \ge 2 \log((L+1)/\varepsilon)`$.
* For $`1 \le i \le L - 1`$: let $`\mathcal{C}_i = S_0 \times \dots \times S_{i-1}`$, a finite set of tuples of distinct primes. For each $`c \in \mathcal{C}_i`$, the primes $`p`$ with $`E_i(c) \mid \mathrm{ord}_p(2)`$ have divergent reciprocal sum by Lemma 13, and remain so after removing the finitely many primes of $`S_0 \cup \dots \cup S_{i-1}`$. So there is a finite set $`S_i`$, disjoint from the earlier ones, with
```math
\sum_{p \in S_i,\ E_i(c) \mid \mathrm{ord}_p(2)} \frac1p \;\ge\; 2 \log \frac{(L+1)\,\lvert \mathcal{C}_i \rvert}{\varepsilon} \qquad \text{for every } c \in \mathcal{C}_i.
```
* $`S_L`$: likewise, with $`\mathcal{C}_L = S_0 \times \dots \times S_{L-1}`$ and, for $`c = (p_0, \dots, p_{L-1})`$, the condition $`p_{L-1} \mid \mathrm{ord}_r(2)`$ on $`r \in S_L`$ (Lemma 13 with $`E = p_{L-1}`$).

Say that $`q`$ fails stage $`0`$ if no $`p \in S_0`$ has $`p \parallel q`$, and fails stage $`i \ge 1`$ if for some $`c \in \mathcal{C}_i`$ no admissible $`p \in S_i`$ for $`c`$ has $`p \parallel q`$. By Lemma 14 and the choice of the sets, the odd $`q`$ failing stage $`i`$ have density at most $`\lvert \mathcal{C}_i \rvert \cdot \varepsilon / ((L+1) \lvert \mathcal{C}_i \rvert) = \varepsilon/(L+1)`$ (with $`\lvert \mathcal{C}_0 \rvert = 1`$). So all but a set of upper density at most $`\varepsilon`$ of odd $`q`$ fail no stage.

Such a $`q`$ contains a prime chain of length $`L`$. Pick $`p_0 \in S_0`$ with $`p_0 \parallel q`$. Given $`c = (p_0, \dots, p_{i-1}) \in \mathcal{C}_i`$, passing stage $`i`$ gives $`p_i \in S_i`$ with $`p_i \parallel q`$ and $`E_i(c) \mid \mathrm{ord}_{p_i}(2)`$. At the last stage it gives $`r \in S_L`$ dividing $`q`$ with $`p_{L-1} \mid \mathrm{ord}_r(2)`$. The primes are distinct because the sets are disjoint. By Lemma 11, $`\kappa_{\mathrm{trap}}(q) \ge L`$ and $`\kappa \ge L`$.

Since $`\varepsilon`$ was arbitrary, the exceptional set has density $`0`$. $`\square`$

The proof gives no rate, and the convergence is very slow: the sets $`S_i`$ must contain primes whose reciprocal sums are large, so typical behaviour sets in only at enormous sizes. In the range one can search, deep traps are rare.

### 6.4 The smallest deep traps

**Computation.** A scan of all odd $`q \lt 12000`$ with $`\kappa \ge 2`$ (there are $`280`$), computing $`\kappa_{\mathrm{trap}}`$ through Proposition 6, finds $`\kappa_{\mathrm{trap}}(q) = 2`$ for exactly

| $`q`$ | factorization | $`d`$ | $`g_0`$ | $`u_q`$ | $`\kappa`$ | $`\kappa_{\mathrm{trap}}`$ |
| --- | --- | --- | --- | --- | --- | --- |
| 7959 | $`3 \cdot 7 \cdot 379`$ | 378 | 21 | 189 | 3 | 2 |
| 10533 | $`3 \cdot 3511`$ | 3510 | 10533 | 94797 | 3 | 2 |
| 10887 | $`3 \cdot 19 \cdot 191`$ | 1710 | 57 | 171 | 2 | 2 |
| 11571 | $`3 \cdot 7 \cdot 19 \cdot 29`$ | 252 | 21 | 63 | 2 | 2 |

and $`\kappa_{\mathrm{trap}}(q) \le 1`$ for every other $`q \lt 12000`$. In particular $`7959`$ is the smallest multiplier with a trap of depth $`2`$. The lower bounds $`\kappa_{\mathrm{trap}} \ge 2`$ are proved by hand below for $`7959`$ and $`10533`$; the others, and all upper bounds, rest on the computation.

**$`7959`$.** Here $`\mathrm{ord}_{379}(2) = 378`$ (as $`2^{189} \equiv -1`$, $`2^{126} \not\equiv 1`$, $`2^{54} \not\equiv 1 \pmod{379}`$), so $`d = 378`$, $`\nu_3 = 3`$, $`\nu_7 = 1`$, $`g_0 = 21`$, $`u_q = 189`$ and $`\kappa = 3`$.
1. Along a fibre, $`c_0`$ takes every value mod $`189`$, so some $`t \in V_q`$ has $`c_0(t) \equiv 1 \pmod{189}`$.
2. A successor is $`z' \equiv 1 \pmod{189}`$ with $`z' \equiv 2^{-a} \pmod{7959}`$; compatibility mod $`21`$ means $`6 \mid a`$, which is possible. So $`m(t) \ge 2`$.
3. Every successor is a dead end: $`6 \mid a = a_0(z')`$ gives $`2^a \equiv 1 \pmod 9`$, and $`z' \equiv 1 \pmod 9`$, so $`9 \mid 2^a z' - 1`$. As $`3 \parallel q`$, $`c_0(z') \equiv 0 \pmod 3`$, and $`z'`$ has no out-edge by Proposition 7.

**$`10533`$.** Here the locking prime is the Wieferich prime $`3511`$, with $`\mathrm{ord}_{3511}(2) = 1755 = 3^3 \cdot 5 \cdot 13`$. So $`d = 3510`$, $`v_3(2^d - 1) = 1 + 3`$ gives $`\nu_3 = 3`$, and $`v_{3511}(2^d - 1) = 2`$ gives $`\nu_{3511} = 1`$. Hence $`u_q = 3^3 \cdot 3511`$, $`g_0 = q`$, $`u_q^* = 9`$ and $`\kappa = 3`$. Take $`t \in V_q`$ with $`c_0(t) \equiv 1 \pmod{u_q}`$. A successor $`z'`$ needs $`2^{-a} \equiv 1 \pmod q`$, that is $`a = d`$, which is possible. Then $`z' \equiv 1 \pmod{27}`$ and $`2^d \equiv 1 \pmod{81}`$, so $`27 \mid 2^d z' - 1`$, hence $`c_0(z') \equiv 0 \pmod 9`$, and $`z'`$ is a dead end. So $`m(t) = 2`$.

For $`10533`$ the locking bound of Proposition 10 is $`3`$ ($`\delta_3 = 3`$, $`\nu_3 - \alpha_3 = 2`$), so that bound is not always attained.

**A trap of depth $`3`$.** Let $`q = 3 \cdot 3511 \cdot 21067 = 221898711`$. Here $`21067`$ is prime with $`\mathrm{ord}_{21067}(2) = 21066 = 2 \cdot 3 \cdot 3511`$. So $`d = 2 \cdot 3^3 \cdot 5 \cdot 13 \cdot 3511`$, $`\nu_3 = 3`$, $`\nu_{3511} = 2`$ (as $`3511`$ is Wieferich and $`3511 \parallel d`$), $`\nu_{21067} = 0`$, hence $`u_q = 3^3 \cdot 3511^2`$, $`g_0 = 3 \cdot 3511`$ and $`\kappa = 3`$.
* Every exponent compatible with a residue $`\equiv 1 \pmod{g_0}`$ is a multiple of $`\mathrm{ord}_{g_0}(2) = 3510`$, and for such $`a`$, $`v_3(2^a - 1) \ge 4`$ and $`v_{3511}(2^a - 1) \ge 2`$.
* Take $`t \in V_q`$ with $`c_0(t) \equiv 1 + q \pmod{u_q}`$ (possible as in Lemma 11). Its successors satisfy $`z_1 \equiv 1 + q \pmod{3^3 \cdot 3511^2}`$, so $`2^{a} z_1 - 1 \equiv q`$ modulo that number, and $`c_0(z_1) \equiv 1 \pmod{3^2 \cdot 3511}`$.
* The successors of any $`z_1`$ satisfy $`z_2 \equiv 1 \pmod{3^2 \cdot 3511}`$, so again $`3510 \mid a`$ and $`2^a \equiv 1 \pmod{81}`$; then $`9 \mid 2^a z_2 - 1`$, $`c_0(z_2) \equiv 0 \pmod 3`$, and $`z_2`$ is a dead end.

Paths of length $`2`$ exist: $`c_0(t) \equiv 1 \pmod{g_0}`$ gives a successor $`z_1`$, and $`c_0(z_1) \equiv 1 \pmod{g_0}`$ gives it a successor in turn. So $`L(t) = 2 \lt \kappa`$, $`t`$ is trapped, and $`m(t) = 3`$. The computation through Proposition 6 confirms $`\kappa_{\mathrm{trap}}(221898711) = 3`$. Whether this is the smallest $`q`$ with $`\kappa_{\mathrm{trap}} \ge 3`$ is not known.

## 7. Open questions

1. **Smallest deep traps.** Let $`b(n)`$ be the least $`q`$ with $`\kappa_{\mathrm{trap}}(q) \ge n`$. Then $`b(1) = 21`$, $`b(2) = 7959`$ and $`b(3) \le 221898711`$. What is $`b(3)`$, and how does $`b(n)`$ grow?
2. **Typical size.** Theorem 15 says $`\kappa_{\mathrm{trap}}(q) \to \infty`$ on a set of density $`1`$, without a rate. What is the normal order of $`\kappa(q)`$ and of $`\kappa_{\mathrm{trap}}(q)`$, and is their difference typically bounded?
3. **Several primes in $`u_q^*`$.** Is $`\kappa_{\mathrm{trap}} \le 1 + \max_p \lceil M_1(p)/\alpha_p \rceil`$ in general, with $`M_1(p) = \min(\delta_p, \nu_p - \alpha_p)`$? It holds on every computed case, including $`221898711`$.
4. **A formula.** Is $`\kappa_{\mathrm{trap}}(q)`$ determined by the local data $`(\alpha_p, \nu_p, \delta_p)`$ together with the graph on the primes of $`g_0`$ in which $`p`$ locks $`p'`$ when $`p'^{\,\alpha_{p'}} \mid \mathrm{ord}_p(2)`$? Lemma 11 and Proposition 10 are special cases of what such a formula would have to contain.
5. **Prime multipliers.** For prime $`q = p`$, $`\kappa \ge 2`$ holds exactly when $`p^3 \mid 2^{p-1} - 1`$. Would such a prime have $`\kappa_{\mathrm{trap}} \ge 2`$? Proposition 10 allows up to $`\nu_p`$.
6. **Growth of dense orbits.** A branching heuristic, in which each exponent yields an odd predecessor with probability $`1/q`$, predicts $`\lvert R_q(t) \cap [1, X] \rvert \approx X^{\gamma_q}`$ for dense $`t`$, where $`q^{\gamma - 1} = 2^\gamma - 1`$: $`\gamma_3 = 1`$, $`\gamma_5 \approx 0.651`$, $`\gamma_{21} \approx 0.0868`$, $`\gamma_{39} \approx 0.0426`$, $`\gamma_{55} \approx 0.0292`$. So for $`q \ge 5`$ a dense backward orbit would have natural density $`0`$, although its closure has full Haar measure. Counting $`R_5(13) \cap [1, 2^{28}]`$ would test this.
7. **Odd composite moduli.** Proposition 3 rules out odd prime powers as witnesses of a trap. Can the image of $`R_q(t)`$ in $`\prod_{p \text{ odd}} \mathbb{Z}_p`$ be Haar-null? Proposition 8 gives a small but positive proportion $`(d + q)/(qu)`$ modulo $`2^d - 1`$ for $`t = 1`$.

## 8. Lean 4.35

Theorem 1, Corollary 4 and Theorem 9 are machine-checked in Lean 4.35 core, without Mathlib. Each depends only on the axioms `[propext, Quot.sound]` (no `Classical.choice`). The remaining results are proved on paper.
