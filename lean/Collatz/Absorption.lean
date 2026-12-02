import Collatz.GeneralTheoremAProof
import Collatz.GeneralTheoremB

/-! Absorption Corollary (SUPPLEMENTS_B.md).

    Every forward orbit reaches a target satisfying Proposition 1 (a "dense" target),
    and stays among such targets; every periodic point is a dense target; and every
    arithmetic progression is sufficient: every forward orbit merges with the forward
    orbit of some element of the progression, beyond any prescribed bound.

    The dense target is produced positively (an explicit element of its backward orbit
    satisfying (H)), not merely as "not a Theorem B target". Choice-free. -/

namespace Collatz

section Absorption
variable {q : Nat}

theorem reaches_refl (n : Nat) : Reaches q n n := ⟨0, rfl⟩

theorem reaches_halve (j : Nat) : ∀ c, Reaches q (2 ^ c * j) j
  | 0 => by rw [Nat.pow_zero, Nat.one_mul]; exact reaches_refl j
  | c + 1 => by
    have h : 2 ^ (c + 1) * j = 2 * (2 ^ c * j) := by rw [Nat.pow_succ]; ac_rfl
    rw [h]
    exact reaches_trans q ⟨1, collatz_double q _⟩ (reaches_halve j c)

theorem reaches_odd_step {t : Nat} (h : t % 2 = 1) : Reaches q t (q * t + 1) :=
  ⟨1, by show collatz q t = q * t + 1; unfold collatz; simp only [show ¬ (t % 2 = 0) by omega, ↓reduceIte]⟩

private theorem half_pos {n : Nat} (h1 : 1 ≤ n) (he : n % 2 = 0) : 1 ≤ n / 2 := by omega
private theorem half_le {n f : Nat} (h2 : n ≤ f + 1) : n / 2 ≤ f := by omega
private theorem not_pos_zero {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 0) : False := by omega

/-- Odd part of a positive integer. -/
theorem odd_part : ∀ f n, 1 ≤ n → n ≤ f → ∃ c j, n = 2 ^ c * j ∧ j % 2 = 1 ∧ 1 ≤ j
  | 0, _, h1, h2 => (not_pos_zero h1 h2).elim
  | f + 1, n, h1, h2 => by
    match Nat.mod_two_eq_zero_or_one n with
    | Or.inr ho => exact ⟨0, n, by rw [Nat.pow_zero, Nat.one_mul], ho, h1⟩
    | Or.inl he =>
      obtain ⟨c, j, hj, hjo, hj1⟩ := odd_part f (n / 2) (half_pos h1 he) (half_le h2)
      refine ⟨c + 1, j, ?_, hjo, hj1⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ c) 2, Nat.mul_assoc, ← hj]
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)).symm

/-- The next odd value on the forward orbit of an odd t ≥ 1. -/
theorem next_odd (hodd : q % 2 = 1) {t : Nat} (ht : t % 2 = 1) :
    ∃ c t', q * t + 1 = 2 ^ c * t' ∧ t' % 2 = 1 ∧ 1 ≤ t' ∧ 1 ≤ c := by
  obtain ⟨c, t', h, ho, h1⟩ := odd_part (q * t + 1) (q * t + 1) (by omega) (Nat.le_refl _)
  refine ⟨c, t', h, ho, h1, ?_⟩
  have hp : (q * t) % 2 = 1 := by rw [Nat.mul_mod, hodd, ht]
  match c with
  | 0 =>
    rw [Nat.pow_zero, Nat.one_mul] at h
    generalize q * t = P at h hp
    omega
  | c + 1 => omega

/-- Following the forward orbit of x ≥ 1 through n + 1 further odd values gives a
    backward chain of n + 1 odd steps ending at the target reached. -/
theorem forward_chain (hodd : q % 2 = 1) {x : Nat} (hx : 1 ≤ x) :
    ∀ n, ∃ t w k, Reaches q x t ∧ t % 2 = 1 ∧ 1 ≤ t ∧ Chain q t (n + 1) w k ∧ 1 ≤ k 1
  | 0 => by
    obtain ⟨c, o, hxo, hoo, ho1⟩ := odd_part x x hx (Nat.le_refl x)
    obtain ⟨c', t, h, hto, ht1, hc'⟩ := next_odd hodd hoo
    refine ⟨t, fun _ => o, fun _ => c', ?_, hto, ht1, ⟨fun _ _ _ => ⟨hoo, ho1⟩, h, ?_⟩, hc'⟩
    · have h1 : Reaches q x o := by rw [hxo]; exact reaches_halve o c
      have h2 : Reaches q o (q * o + 1) := reaches_odd_step hoo
      rw [h] at h2
      exact reaches_trans q h1 (reaches_trans q h2 (reaches_halve t c'))
    · intro l h1 h2; omega
  | n + 1 => by
    obtain ⟨t, w, k, hR, hto, ht1, hch, hk1⟩ := forward_chain hodd hx n
    obtain ⟨c', t', h, ht'o, ht'1, hc'⟩ := next_odd hodd hto
    refine ⟨t', fun l => if l = 1 then t else w (l - 1), fun l => if l = 1 then c' else k (l - 1),
      ?_, ht'o, ht'1, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h2 : Reaches q t (q * t + 1) := reaches_odd_step hto
      rw [h] at h2
      exact reaches_trans q hR (reaches_trans q h2 (reaches_halve t' c'))
    · intro l h1 h2
      by_cases hl : l = 1
      · simp only [hl, ↓reduceIte]; exact ⟨hto, ht1⟩
      · simp only [hl, ↓reduceIte]; exact hch.1 (l - 1) (by omega) (by omega)
    · simp only [↓reduceIte]; exact h
    · intro l h1 h2
      have hne : ¬ (l + 1 = 1) := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hl : l = 1
      · subst hl; simp only [↓reduceIte]; exact ⟨hch.2.1, hk1⟩
      · simp only [hl, ↓reduceIte]
        have := hch.2.2 (l - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this
    · simp only [↓reduceIte]; exact hc'

/-- `t` is a dense target: some element of its backward orbit satisfies (H)
    (equivalently, by Proposition 1, Theorem A applies to t). -/
def DenseTarget (q t : Nat) : Prop := ∃ z, Reaches q z t ∧ HypH q z

/-- Absorption (1): every forward orbit reaches a dense target, after at most κ + 1
    further odd values (the reached target t carries a chain of κ + 1 odd steps). -/
theorem absorption_reach (hq : 1 < q) (hodd : q % 2 = 1) {x : Nat} (hx : 1 ≤ x) :
    ∃ t, 1 ≤ t ∧ Reaches q x t ∧ DenseTarget q t ∧
      ∃ w k, Chain q t (κq q + 1) w k := by
  obtain ⟨t, w, k, hR, _, ht1, hch, _⟩ := forward_chain hodd hx (κq q)
  obtain ⟨z, hz, hH, _⟩ :=
    prop1_three_to_one hq hodd ht1 (gpath_of_chain hq hodd ht1 hch (κq q) (Nat.le_refl _))
  exact ⟨t, ht1, hR, ⟨z, hz, hH⟩, w, k, hch⟩

/-- Absorption (2): dense targets are forward-invariant. -/
theorem dense_forward {t y : Nat} (ht : DenseTarget q t) (hy : Reaches q t y) :
    DenseTarget q y :=
  let ⟨z, hz, hH⟩ := ht
  ⟨z, reaches_trans q hz hy, hH⟩

theorem iter_period {t k : Nat} (hk : iter (collatz q) k t = t) :
    ∀ n, iter (collatz q) (k * n) t = t
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, iter_add, hk, iter_period hk n]

/-- On a cycle, every point reached from t reaches t back. -/
theorem periodic_return {t y : Nat} (hp : Periodic q t) (hy : Reaches q t y) : Reaches q y t := by
  obtain ⟨k, hk0, hk⟩ := hp
  obtain ⟨j, hj⟩ := hy
  refine ⟨k * j - j, ?_⟩
  have hle : j ≤ k * j := Nat.le_mul_of_pos_left j hk0
  rw [← hj, ← iter_add, Nat.sub_add_cancel hle, iter_period hk j]

/-- Absorption (3): every periodic t ≥ 1 is a dense target. -/
theorem periodic_dense (hq : 1 < q) (hodd : q % 2 = 1) {t : Nat} (ht : 1 ≤ t)
    (hp : Periodic q t) : DenseTarget q t := by
  obtain ⟨y, _, hy, hd, _⟩ := absorption_reach hq hodd ht
  obtain ⟨z, hz, hH⟩ := hd
  exact ⟨z, reaches_trans q hz (periodic_return hp hy), hH⟩

/-- Absorption (4), sufficiency: for every x ≥ 1 and every arithmetic progression
    a + bℕ, the forward orbit of x merges with the forward orbit of some w ≡ a (mod b)
    with w > B, for any bound B. -/
theorem absorption_sufficient (hq : 1 < q) (hodd : q % 2 = 1) {x : Nat} (hx : 1 ≤ x)
    (a b B : Nat) (hb : 1 ≤ b) :
    ∃ t w, Reaches q x t ∧ Reaches q w t ∧ w % b = a % b ∧ B < w := by
  obtain ⟨t, ht1, hR, hd, _⟩ := absorption_reach hq hodd hx
  obtain ⟨_, _, _, hA⟩ := general_theorem_A hq hodd ht1 hd b hb
  obtain ⟨w, hw, hwm, hwB, _⟩ := hA a B
  exact ⟨t, w, hR, hw, hwm, hwB⟩

end Absorption

end Collatz
