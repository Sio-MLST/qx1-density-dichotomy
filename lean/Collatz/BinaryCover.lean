import Collatz.SingleStep

/-! Binary Covering Lemma (SUPPLEMENTS_A.md).

    Let m' > 1, let e ≥ 1 with 2^e ≡ 1 (mod m'), let λ ≥ 1 and c with q^λ ≡ 2^c (mod m')
    (λ = λ_H is the order of q modulo ⟨2⟩), and let m' < 2^{s₀}. Then every residue mod m'
    is a sum Σ_{i < λ s₀} q^i 2^{f(i)}, i.e. `Covers q m' (λ * s₀)`. Hence the least covering
    length used in Theorem A satisfies γ ≤ λ · s₀, which for s₀ = ⌈log₂(m'+1)⌉ is logarithmic
    in m' (instead of the Chowla bound of order m'/φ(e)).

    Proof: each class c ∈ [1, m'] is a sum of exactly s₀ powers of 2 mod m' (binary digits,
    padded by splitting 2^j = 2^{j−1} + 2^{j−1} and 1 ≡ 2^{e−1} + 2^{e−1}); write the
    target as c₀ + q·m' + … + q^{λ−1}·m', and add the s₀ blocks of λ terms one at a time,
    using q^λ · 2^{(e−1)c} ≡ 1 to move a block up by λ positions. Choice-free. -/

namespace Collatz

section BinaryCover

/-- Σ_{p < n} g p. -/
def sumTo (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo g n + g n

theorem sumTo_add (g : Nat → Nat) (a : Nat) : ∀ n, sumTo g (a + n) = sumTo g a + sumTo (fun p => g (a + p)) n
  | 0 => rfl
  | n + 1 => by
    show sumTo g (a + n) + g (a + n) = sumTo g a + (sumTo (fun p => g (a + p)) n + g (a + n))
    rw [sumTo_add g a n, Nat.add_assoc]

theorem sumTo_congr (g h : Nat → Nat) : ∀ n, (∀ p, p < n → g p = h p) → sumTo g n = sumTo h n
  | 0, _ => rfl
  | n + 1, H => by
    show sumTo g n + g n = sumTo h n + h n
    rw [sumTo_congr g h n (fun p hp => H p (Nat.lt_succ_of_lt hp)), H n (Nat.lt_succ_self n)]

theorem sumTo_plus (g h : Nat → Nat) : ∀ n, sumTo (fun p => g p + h p) n = sumTo g n + sumTo h n
  | 0 => rfl
  | n + 1 => by
    show sumTo _ n + (g n + h n) = (sumTo g n + g n) + (sumTo h n + h n)
    rw [sumTo_plus g h n]; ac_rfl

theorem sumTo_mul (g : Nat → Nat) (K : Nat) : ∀ n, sumTo (fun p => K * g p) n = K * sumTo g n
  | 0 => rfl
  | n + 1 => by
    show sumTo _ n + K * g n = K * (sumTo g n + g n)
    rw [sumTo_mul g K n, Nat.mul_add]

theorem sumTo_mod (g h : Nat → Nat) (m : Nat) :
    ∀ n, (∀ p, p < n → g p % m = h p % m) → sumTo g n % m = sumTo h n % m
  | 0, _ => rfl
  | n + 1, H => by
    show (sumTo g n + g n) % m = (sumTo h n + h n) % m
    rw [Nat.add_mod, sumTo_mod g h m n (fun p hp => H p (Nat.lt_succ_of_lt hp)),
      H n (Nat.lt_succ_self n), ← Nat.add_mod]

theorem sumTo_zero_fn : ∀ n, sumTo (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by show sumTo _ n + 0 = 0; rw [sumTo_zero_fn n]

/-- The list realizing Σ_{p<n} q^p 2^{f p} as a `wsum`. -/
def wlist (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => f n :: wlist f n

theorem wlist_length (f : Nat → Nat) : ∀ n, (wlist f n).length = n
  | 0 => rfl
  | n + 1 => by show (wlist f n).length + 1 = n + 1; rw [wlist_length f n]

theorem wsum_wlist (q : Nat) (f : Nat → Nat) :
    ∀ n, wsum q (wlist f n) = sumTo (fun p => q ^ p * 2 ^ f p) n
  | 0 => rfl
  | n + 1 => by
    show q ^ (wlist f n).length * 2 ^ f n + wsum q (wlist f n) = _
    rw [wlist_length, wsum_wlist q f n]
    show _ = sumTo _ n + q ^ n * 2 ^ f n
    rw [Nat.add_comm]

/-- P_n(x): x is (mod m') a sum Σ_{p<n} q^p 2^{f p}. -/
def Rep (q m' n x : Nat) : Prop := ∃ f : Nat → Nat, sumTo (fun p => q ^ p * 2 ^ f p) n % m' = x % m'

variable {q m' : Nat}

/-- Concatenation: P_λ(a) and P_n(b) give P_{λ+n}(a + b), when q^λ 2^{c'} ≡ 1. -/
theorem rep_concat {lam c' a b n : Nat} (hK : q ^ lam * 2 ^ c' % m' = 1 % m')
    (ha : Rep q m' lam a) (hb : Rep q m' n b) : Rep q m' (lam + n) (a + b) := by
  obtain ⟨f1, hf1⟩ := ha
  obtain ⟨f2, hf2⟩ := hb
  refine ⟨fun p => if p < lam then f1 p else f2 (p - lam) + c', ?_⟩
  rw [sumTo_add]
  have e1 : sumTo (fun p => q ^ p * 2 ^ (if p < lam then f1 p else f2 (p - lam) + c')) lam
      = sumTo (fun p => q ^ p * 2 ^ f1 p) lam :=
    sumTo_congr _ _ lam (fun p hp => by simp only [hp, ↓reduceIte])
  have e2 : sumTo (fun p => q ^ (lam + p) * 2 ^ (if lam + p < lam then f1 (lam + p)
        else f2 (lam + p - lam) + c')) n
      = sumTo (fun p => (q ^ lam * 2 ^ c') * (q ^ p * 2 ^ f2 p)) n := by
    apply sumTo_congr; intro p _
    have hn : ¬ (lam + p < lam) := Nat.not_lt.2 (Nat.le_add_right lam p)
    simp only [hn, ↓reduceIte, Nat.add_sub_cancel_left, Nat.pow_add]
    ac_rfl
  rw [e1, e2, sumTo_mul, Nat.add_mod, Nat.mul_mod, hK, ← Nat.mul_mod, Nat.one_mul, hf1, hf2,
    ← Nat.add_mod]

/-- Sums of U blocks: Σ_{r<λ} q^r Σ_{u<U} 2^{E r u} is in P_{λ U}. -/
theorem rep_blocks {lam c' : Nat} (hK : q ^ lam * 2 ^ c' % m' = 1 % m') (E : Nat → Nat → Nat) :
    ∀ U, Rep q m' (lam * U) (sumTo (fun r => q ^ r * sumTo (fun u => 2 ^ E r u) U) lam)
  | 0 => ⟨fun _ => 0, by
      rw [Nat.mul_zero, sumTo_congr (fun r => q ^ r * sumTo (fun u => 2 ^ E r u) 0) (fun _ => 0)
        lam (fun p _ => Nat.mul_zero _), sumTo_zero_fn]
      rfl⟩
  | U + 1 => by
    have h := rep_concat hK ⟨fun r => E r U, rfl⟩ (rep_blocks hK E U)
    rw [show lam * (U + 1) = lam + lam * U by rw [Nat.mul_succ, Nat.add_comm]]
    have e : sumTo (fun r => q ^ r * sumTo (fun u => 2 ^ E r u) (U + 1)) lam
        = sumTo (fun p => q ^ p * 2 ^ E p U) lam
          + sumTo (fun r => q ^ r * sumTo (fun u => 2 ^ E r u) U) lam := by
      rw [← sumTo_plus]
      apply sumTo_congr; intro p _
      show q ^ p * (sumTo _ U + 2 ^ E p U) = _
      rw [Nat.mul_add, Nat.add_comm]
    rw [e]; exact h

theorem ite_neg' {α : Type} {c : Prop} [inst : Decidable c] (a b : α) (h : ¬ c) :
    @ite α c inst a b = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue h' => exact absurd h' h

/-! ### Binary digits, padded to exactly s₀ powers of 2 -/

theorem two_le_of_ne_one {c : Nat} (h1 : 1 ≤ c) (hc1 : ¬ c = 1) : 2 ≤ c := by omega

theorem half_facts {c s : Nat} (h1 : 1 ≤ c) (hc1 : ¬ c = 1) (h2 : c < 2 ^ (s + 1)) :
    1 ≤ c / 2 ∧ c / 2 < 2 ^ s :=
  ⟨Nat.div_pos (two_le_of_ne_one h1 hc1) (by decide),
   (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_succ]; exact h2)⟩

theorem even_odd_split (c : Nat) : c = 2 * (c / 2) + c % 2 ∧ c % 2 < 2 :=
  ⟨(Nat.div_add_mod c 2).symm, Nat.mod_lt c (by decide)⟩

theorem binary_digits : ∀ s c, 1 ≤ c → c < 2 ^ s →
    ∃ (n : Nat) (j : Nat → Nat), 1 ≤ n ∧ n ≤ s ∧ sumTo (fun u => 2 ^ j u) n = c
  | 0, c, h1, h2 => by rw [Nat.pow_zero] at h2; exact absurd h1 (Nat.not_le.2 h2)
  | s + 1, c, h1, h2 => by
    by_cases hc1 : c = 1
    · exact ⟨1, fun _ => 0, Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le s), by rw [hc1]; rfl⟩
    obtain ⟨hh1, hh2⟩ := half_facts h1 hc1 h2
    obtain ⟨n, j, hn1, hns, hsum⟩ := binary_digits s (c / 2) hh1 hh2
    have hdbl : sumTo (fun u => 2 ^ (j u + 1)) n = 2 * (c / 2) := by
      rw [← hsum, ← sumTo_mul]
      apply sumTo_congr; intro p _; rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨hsplit, hlt⟩ := even_odd_split c
    match hr : c % 2, hlt with
    | 0, _ =>
      refine ⟨n, fun u => j u + 1, hn1, Nat.le_succ_of_le hns, ?_⟩
      rw [hdbl]; rw [hr, Nat.add_zero] at hsplit; exact hsplit.symm
    | 1, _ =>
      refine ⟨n + 1, fun u => if u < n then j u + 1 else 0, Nat.succ_le_succ (Nat.zero_le n),
        Nat.succ_le_succ hns, ?_⟩
      show sumTo _ n + 2 ^ (if n < n then j n + 1 else 0) = c
      rw [sumTo_congr _ (fun u => 2 ^ (j u + 1)) n (fun p hp => by simp only [hp, ↓reduceIte]),
        hdbl, ite_neg' _ _ (Nat.lt_irrefl n), Nat.pow_zero]
      rw [hr] at hsplit; exact hsplit.symm

variable {q m' : Nat}

/-- Split one power of 2 into two: a sum of n ≥ 1 powers becomes a sum of n + 1. -/
theorem split_one {e : Nat} (he : 1 ≤ e) (h2e : 2 ^ e % m' = 1 % m') {n c : Nat} {j : Nat → Nat}
    (hn : 1 ≤ n) (h : sumTo (fun u => 2 ^ j u) n % m' = c % m') :
    ∃ j' : Nat → Nat, sumTo (fun u => 2 ^ j' u) (n + 1) % m' = c % m' := by
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let b := if j n0 = 0 then e - 1 else j n0 - 1
  refine ⟨fun u => if u < n0 then j u else b, ?_⟩
  have hpre : sumTo (fun u => 2 ^ (if u < n0 then j u else b)) n0 = sumTo (fun u => 2 ^ j u) n0 :=
    sumTo_congr _ _ n0 (fun p hp => by simp only [hp, ↓reduceIte])
  show (sumTo _ n0 + 2 ^ (if n0 < n0 then j n0 else b) + 2 ^ (if n0 + 1 < n0 then j (n0 + 1) else b)) % m' = _
  rw [hpre, ite_neg' _ _ (Nat.lt_irrefl n0),
    ite_neg' _ _ (Nat.not_lt.2 (Nat.le_succ n0)), Nat.add_assoc,
    ← Nat.two_mul]
  rw [← h]
  show (sumTo _ n0 + 2 * 2 ^ b) % m' = (sumTo _ n0 + 2 ^ j n0) % m'
  by_cases h0 : j n0 = 0
  · have hb : b = e - 1 := by simp only [b, h0, ↓reduceIte]
    rw [hb, h0, Nat.pow_zero, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel he,
      Nat.add_mod, h2e, ← Nat.add_mod]
  · have hb : b = j n0 - 1 := by simp only [b, h0, ↓reduceIte]
    rw [hb, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

theorem pad_digits {e : Nat} (he : 1 ≤ e) (h2e : 2 ^ e % m' = 1 % m') {c : Nat} :
    ∀ k n (j : Nat → Nat), 1 ≤ n → sumTo (fun u => 2 ^ j u) n % m' = c % m' →
      ∃ j' : Nat → Nat, sumTo (fun u => 2 ^ j' u) (n + k) % m' = c % m'
  | 0, _, j, _, h => ⟨j, h⟩
  | k + 1, n, j, hn, h => by
    obtain ⟨j1, h1⟩ := split_one he h2e hn h
    obtain ⟨j2, h2⟩ := pad_digits he h2e k (n + 1) j1 (Nat.succ_le_succ (Nat.zero_le n)) h1
    exact ⟨j2, by rw [show n + (k + 1) = n + 1 + k by ac_rfl]; exact h2⟩

/-- Every c ∈ [1, 2^{s₀}) is, mod m', a sum of exactly s₀ powers of 2. -/
theorem digits_exact {e s0 c : Nat} (he : 1 ≤ e) (h2e : 2 ^ e % m' = 1 % m') (hc : 1 ≤ c)
    (hcs : c < 2 ^ s0) : ∃ j : Nat → Nat, sumTo (fun u => 2 ^ j u) s0 % m' = c % m' := by
  obtain ⟨n, j, hn1, hns, hsum⟩ := binary_digits s0 c hc hcs
  obtain ⟨j', h'⟩ := pad_digits he h2e (s0 - n) n j hn1 (by rw [hsum])
  exact ⟨j', by rw [Nat.add_sub_cancel' hns] at h'; exact h'⟩

/-! ### The Binary Covering Lemma -/

theorem pow_mul_pow_cycle {e c : Nat} (h2e : 2 ^ e % m' = 1 % m') (he : 1 ≤ e) :
    2 ^ c * 2 ^ ((e - 1) * c) % m' = 1 % m' := by
  rw [← Nat.pow_add, show c + (e - 1) * c = e * c by
    rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel he], Nat.pow_mul]
  exact pow_mod_one _ _ _ h2e

/-- Binary Covering Lemma: every residue mod m' is Σ_{i < λ s₀} q^i 2^{f i}. -/
theorem binary_cover {e lam c s0 : Nat} (hm : 1 < m') (he : 1 ≤ e) (h2e : 2 ^ e % m' = 1 % m')
    (hlam : 1 ≤ lam) (hql : q ^ lam % m' = 2 ^ c % m') (hs : m' < 2 ^ s0) :
    Covers q m' (lam * s0) := by
  have hK : q ^ lam * 2 ^ ((e - 1) * c) % m' = 1 % m' := by
    rw [Nat.mul_mod, hql, ← Nat.mul_mod]; exact pow_mul_pow_cycle h2e he
  intro x hx
  have hc0 : 1 ≤ (if x = 0 then m' else x) ∧ (if x = 0 then m' else x) < 2 ^ s0 ∧
      (if x = 0 then m' else x) % m' = x % m' := by
    by_cases h0 : x = 0
    · simp only [h0, ↓reduceIte, Nat.mod_self, Nat.zero_mod]
      exact ⟨Nat.le_of_lt hm, hs, trivial⟩
    · simp only [h0, ↓reduceIte]
      exact ⟨Nat.pos_of_ne_zero h0, Nat.lt_trans hx hs, trivial⟩
  obtain ⟨j0, hj0⟩ := digits_exact he h2e hc0.1 hc0.2.1
  obtain ⟨j1, hj1⟩ := digits_exact (c := m') he h2e (Nat.le_of_lt hm) hs
  let E : Nat → Nat → Nat := fun r => if r = 0 then j0 else j1
  obtain ⟨f, hf⟩ := rep_blocks hK E s0
  refine ⟨wlist f (lam * s0), wlist_length f _, ?_⟩
  rw [wsum_wlist, hf]
  -- Σ_r q^r Σ_u 2^{E r u} ≡ Σ_r q^r c_r ≡ c₀ ≡ x
  have h1 : sumTo (fun r => q ^ r * sumTo (fun u => 2 ^ E r u) s0) lam % m'
      = sumTo (fun r => q ^ r * (if r = 0 then (if x = 0 then m' else x) else m')) lam % m' := by
    apply sumTo_mod; intro r _
    rw [Nat.mul_mod, Nat.mul_mod (q ^ r)]
    congr 2
    by_cases hr : r = 0
    · simp only [E, hr, ↓reduceIte]; exact hj0
    · simp only [E, hr, ↓reduceIte]; exact hj1
  rw [h1]
  obtain ⟨l, rfl⟩ : ∃ l, lam = 1 + l := ⟨lam - 1, by rw [Nat.add_comm, Nat.sub_add_cancel hlam]⟩
  rw [sumTo_add]
  have h2 : sumTo (fun p => q ^ (1 + p) * (if 1 + p = 0 then (if x = 0 then m' else x) else m')) l
      % m' = sumTo (fun _ => 0) l % m' := by
    apply sumTo_mod; intro p _
    have hne : ¬ (1 + p = 0) := by rw [Nat.add_comm]; exact Nat.succ_ne_zero p
    simp only [hne, ↓reduceIte, Nat.mul_mod_left, Nat.zero_mod]
  rw [Nat.add_mod, h2, sumTo_zero_fn, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  show (0 + q ^ 0 * (if 0 = 0 then (if x = 0 then m' else x) else m')) % m' = x % m'
  simp only [↓reduceIte, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  exact hc0.2.2

/-- Consequence for Theorem A: the least covering length is at most λ · s₀. -/
theorem leastCover_le {e lam c s0 : Nat} (hM : Nat.Coprime m' (2 * q)) (heo : IsOrder2 m' e)
    (hm : 1 < m') (hlam : 1 ≤ lam) (hql : q ^ lam % m' = 2 ^ c % m') (hs : m' < 2 ^ s0) :
    leastCover q m' e ≤ lam * s0 :=
  match Nat.lt_or_ge (lam * s0) (leastCover q m' e) with
  | Or.inr h => h
  | Or.inl h => absurd (binary_cover hm heo.1 heo.2.1 hlam hql hs)
      ((leastCover_spec q m' e hM heo).2 _ h)

end BinaryCover

end Collatz
