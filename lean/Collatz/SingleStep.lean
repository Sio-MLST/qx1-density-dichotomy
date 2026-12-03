import Collatz.Depth

/-! Single-Step Theorem (SUPPLEMENTS_A.md).

    Assume κ = 0, t ≥ 1 with t mod q ∈ ⟨2⟩, and every prime factor of m divides q
    (stated as m ∣ q^J). Then for all r and B there is w → t with w ≡ r (mod m),
    B < w ≤ (B + 1) · t · 2^{d m}.

    Every witness is one odd step from t: w = c_k(t) = (2^{a₀ + d k} t − 1)/q. The values
    c_0, …, c_{m−1} are pairwise distinct mod m (lifting the exponent: when κ = 0,
    q m ∣ 2^{d h} − 1 forces m ∣ h), so they cover ℤ/m; and c_{k+m} ≡ c_k (mod m), so
    every class recurs with period m beyond any bound. The exponent d·m is linear in m.
    (The bound is slightly sharper than the d(m+1) stated in earlier drafts because the
    shift a₀ lies in {1, …, d}.) Choice-free. -/

namespace Collatz

section SingleStep
variable {q : Nat}

theorem ss_lt_of_mul_lt {k a b : Nat} (h : k * a < k * b) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl h' => h'
  | Or.inr h' => absurd h (Nat.not_lt.2 (Nat.mul_le_mul_left k h'))

theorem le_of_dvd_val {p a k n : Nat} (hv : Val p k n) (h : p ^ a ∣ n) : a ≤ k :=
  match Nat.lt_or_ge k a with
  | Or.inr hle => hle
  | Or.inl hlt => absurd (Nat.dvd_trans (Nat.pow_dvd_pow p hlt) h) hv.2

/-- κ = 0 means ν_p = 0 at every prime p ∣ q. -/
theorem vp_uu_zero (hq : 1 < q) (hodd : q % 2 = 1) (hκ : κq q = 0) {p : Nat} (hp : IsPrime p)
    (hpq : p ∣ q) : vp p (uu q) = 0 := by
  have hv := val_uq hq hodd hp hpq
  have h1 : uqq q = 1 := (kappaQ_zero_iff q (uu q)).1 hκ
  rw [h1] at hv
  generalize vp p (uu q) = v at hv ⊢
  match v, hv with
  | 0, _ => rfl
  | v + 1, hv =>
    have h := Nat.le_of_dvd Nat.one_pos hv.1
    have h2 : p ≤ p ^ (v + 1) := Nat.le_self_pow (Nat.succ_ne_zero v) p
    have h3 := hp.1
    have h4 := Nat.le_trans h2 h
    exact (Nat.not_lt.2 h4 (Nat.lt_of_lt_of_le (by decide) h3)).elim

/-- Val of q·m at p. -/
theorem val_qm (hq : 1 < q) {m p : Nat} (hm : 1 ≤ m) (hp : IsPrime p) :
    Val p (vp p q + vp p m) (q * m) :=
  val_mul hp (val_vp hp.1 (by omega)) (val_vp hp.1 hm)

/-- Lifting the exponent, κ = 0: for h ≥ 1, q·m ∣ 2^{d h} − 1 ⟺ m ∣ h
    (for m whose primes divide q). Forward direction. -/
theorem lte_forward (hq : 1 < q) (hodd : q % 2 = 1) (hκ : κq q = 0) {m h J : Nat}
    (hm : 1 ≤ m) (hmJ : m ∣ q ^ J) (hh : 0 < h) (hd : q * m ∣ 2 ^ (dq q * h) - 1) : m ∣ h := by
  apply dvd_of_val_le hq hm (fun r hr hrm => isPrime_dvd_pow hr J (Nat.dvd_trans hrm hmJ))
  intro p hp hpq
  have hv := val_2dN hq hodd hp hpq hh
  rw [vp_uu_zero hq hodd hκ hp hpq, Nat.add_zero] at hv
  have h1 : p ^ (vp p q + vp p m) ∣ 2 ^ (dq q * h) - 1 :=
    Nat.dvd_trans (val_qm hq hm hp).1 hd
  have h2 := le_of_dvd_val hv h1
  exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (val_vp hp.1 hh).1

/-- Backward direction (used with h = m): q·m ∣ 2^{d m} − 1. -/
theorem lte_period (hq : 1 < q) (hodd : q % 2 = 1) (hκ : κq q = 0) {m J : Nat}
    (hm : 1 ≤ m) (hmJ : m ∣ q ^ J) : q * m ∣ 2 ^ (dq q * m) - 1 := by
  apply dvd_of_val_le hq (Nat.mul_pos (by omega) hm)
  · intro r hr hrqm
    rcases isPrime_dvd_mul hr hrqm with h | h
    · exact h
    · exact isPrime_dvd_pow hr J (Nat.dvd_trans h hmJ)
  intro p hp hpq
  have hv := val_2dN hq hodd hp hpq hm
  rw [vp_uu_zero hq hodd hκ hp hpq, Nat.add_zero] at hv
  rw [val_unique (val_vp hp.1 (Nat.mul_pos (by omega) hm)) (val_qm hq hm hp)]
  exact hv.1

/-- The one-step witnesses c_k = cj q t k satisfy q c_{k+m} + 1 = 2^{dm} (q c_k + 1). -/
theorem cj_shift (hq : 1 < q) (hodd : q % 2 = 1) {t : Nat} (hH : ∃ i, t % q = 2 ^ i % q)
    (ht : 1 ≤ t) (k m : Nat) :
    q * cj q t (k + m) + 1 = 2 ^ (dq q * m) * (q * cj q t k + 1) := by
  rw [(cj_spec hq hodd hH ht (k + m)).1, (cj_spec hq hodd hH ht k).1, ← Nat.mul_assoc,
    ← Nat.pow_add]
  congr 2
  rw [Nat.mul_add]; ac_rfl

/-- From q c' + 1 = G (q c + 1) with q m ∣ G − 1: c' ≡ c (mod m) and c ≤ c'. -/
theorem shift_congr {m c c' G : Nat} (hq : 0 < q) (hG : 1 ≤ G)
    (hrel : q * c' + 1 = G * (q * c + 1)) (hd : q * m ∣ G - 1) : c' % m = c % m ∧ c ≤ c' := by
  have hle : q * c ≤ q * c' := by
    have := Nat.mul_le_mul_right (q * c + 1) hG
    rw [Nat.one_mul] at this; omega
  have hcc : c ≤ c' := Nat.le_of_mul_le_mul_left hle hq
  have hdiff : q * (c' - c) = (G - 1) * (q * c + 1) := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul, ← hrel]; omega
  have h1 : q * m ∣ q * (c' - c) := by rw [hdiff]; exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
  obtain ⟨s, hs⟩ := Nat.dvd_of_mul_dvd_mul_left hq h1
  have e : c' = c + m * s := by omega
  exact ⟨by rw [e, Nat.add_mul_mod_self_left], hcc⟩

theorem sub_rel {A A' G Y : Nat} (hG1 : 1 ≤ G) (hrel : A' + 1 = G * Y) (hY : A + 1 = Y) :
    A ≤ A' ∧ A' - A = (G - 1) * Y := by
  have h1 : Y ≤ G * Y := Nat.le_mul_of_pos_left Y hG1
  rw [Nat.sub_mul, Nat.one_mul]
  generalize G * Y = P at h1 hrel ⊢
  have hA : A ≤ A' := by omega
  refine ⟨hA, ?_⟩
  rw [← hrel, ← hY, Nat.add_sub_add_right]

theorem pos_of_one_le {m : Nat} (h : 1 ≤ m) : 0 < m := h
theorem pos_of_one_lt {q : Nat} (h : 1 < q) : 0 < q := by omega
theorem sub_pos_of_lt' {a b : Nat} (h : a < b) : 0 < b - a := by omega
theorem gap_false {k k' m : Nat} (h1 : k < k') (h2 : k' < m) (h3 : m ≤ k' - k) : False := by omega

/-- The witnesses c_0, …, c_{m−1} are pairwise distinct mod m. -/
theorem cj_inj (hq : 1 < q) (hodd : q % 2 = 1) (hκ : κq q = 0) {t m J : Nat}
    (hH : ∃ i, t % q = 2 ^ i % q) (ht : 1 ≤ t) (hm : 1 ≤ m) (hmJ : m ∣ q ^ J)
    {k k' : Nat} (hkk : k < k') (hk' : k' < m)
    (heq : cj q t k % m = cj q t k' % m) : False := by
  have hmd : m ∣ cj q t k' - cj q t k :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
  clear heq
  have hrel := cj_shift hq hodd hH ht k (k' - k)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hkk)] at hrel
  generalize hG : 2 ^ (dq q * (k' - k)) = G at hrel
  have hG1 : 1 ≤ G := by rw [← hG]; exact Nat.one_le_two_pow
  generalize hY : q * cj q t k + 1 = Y at hrel
  obtain ⟨hle, hsub⟩ := sub_rel hG1 hrel hY
  have hcc : cj q t k ≤ cj q t k' := Nat.le_of_mul_le_mul_left hle (pos_of_one_lt hq)
  have hdiff : q * (cj q t k' - cj q t k) = (G - 1) * Y := by rw [Nat.mul_sub]; exact hsub
  have h1 : q * m ∣ (G - 1) * Y := by rw [← hdiff]; exact Nat.mul_dvd_mul_left q hmd
  -- Y = 2^{a₀ + d k} t is coprime to q·m
  have hY' : Y = 2 ^ (a0 q t + dq q * k) * t := by rw [← hY]; exact (cj_spec hq hodd hH ht k).1
  have hcq : Nat.Coprime q Y := by
    have h2 : Nat.Coprime q (2 ^ (a0 q t + dq q * k)) :=
      Nat.Coprime.pow_right _ (coprime_two_of_odd hodd)
    obtain ⟨i, hi⟩ := hH
    have h3 : Nat.Coprime q t := Nat.Coprime.symm (coprime_of_mod_pow2 hodd hi)
    rw [hY']; exact Nat.Coprime.mul_right h2 h3
  have hcm : Nat.Coprime m Y :=
    Nat.Coprime.coprime_dvd_left hmJ (Nat.Coprime.pow_left J hcq)
  have h2 : q * m ∣ G - 1 := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.mul_left hcq hcm) h1
  rw [← hG] at h2
  exact gap_false hkk hk' (Nat.le_of_dvd (sub_pos_of_lt' hkk)
    (lte_forward hq hodd hκ hm hmJ (sub_pos_of_lt' hkk) h2))

/-- The witnesses c_0, …, c_{m−1} cover every class mod m. -/
theorem cj_cover (hq : 1 < q) (hodd : q % 2 = 1) (hκ : κq q = 0) {t m J : Nat}
    (hH : ∃ i, t % q = 2 ^ i % q) (ht : 1 ≤ t) (hm : 1 ≤ m) (hmJ : m ∣ q ^ J) (r : Nat) :
    ∃ k, k < m ∧ cj q t k % m = r % m := by
  let L := (List.range m).map (fun k => cj q t k % m)
  have hnd : L.Nodup := by
    apply List.pairwise_map.2
    apply List.Pairwise.imp_of_mem _ (my_nodup_range m)
    intro a b ha hb hab heq
    rw [List.mem_range] at ha hb
    rcases Nat.lt_or_ge a b with h | h
    · exact cj_inj hq hodd hκ hH ht hm hmJ h hb heq
    · rcases Nat.lt_or_ge b a with h' | h'
      · exact cj_inj hq hodd hκ hH ht hm hmJ h' ha heq.symm
      · exact hab (Nat.le_antisymm h' h)
  have hsub : ∀ x ∈ L, x ∈ List.range m := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (Nat.mod_lt _ (pos_of_one_le hm))
  have hlen : (List.range m).length ≤ L.length := by
    simp only [L, List.length_map, Nat.le_refl]
  have hr := nodup_full hnd hsub hlen (r % m) (List.mem_range.2 (Nat.mod_lt _ (pos_of_one_le hm)))
  obtain ⟨k, hk, he⟩ := List.mem_map.1 hr
  exact ⟨k, List.mem_range.1 hk, he⟩

theorem grow_step {q c c' n G : Nat} (hG2 : 2 ≤ G) (h : q * c' + 1 = G * (q * c + 1))
    (ih : n + 1 ≤ c) : n + 1 + 1 ≤ c' := by
  have h3 : q * c < q * c' := by
    have h2 : 2 * (q * c + 1) ≤ G * (q * c + 1) := Nat.mul_le_mul_right _ hG2
    generalize q * c = X at h h2 ⊢
    generalize q * c' = X' at h ⊢
    generalize G * (X + 1) = Z at h h2
    omega
  have h4 := ss_lt_of_mul_lt h3
  clear h h3
  omega

theorem exp_le {a d k m : Nat} (h1 : a ≤ d) (h2 : d * k + d ≤ d * m) : a + d * k ≤ d * m := by
  generalize d * k = A at h2 ⊢
  generalize d * m = M at h2 ⊢
  omega

/-- Single-Step Theorem. -/
theorem single_step (hq : 1 < q) (hodd : q % 2 = 1) (hκ : κq q = 0) {t m J : Nat}
    (ht : 1 ≤ t) (hH : ∃ i, t % q = 2 ^ i % q) (hm : 1 ≤ m) (hmJ : m ∣ q ^ J) (r B : Nat) :
    ∃ w, Reaches q w t ∧ w % m = r % m ∧ B < w ∧ w ≤ (B + 1) * t * 2 ^ (dq q * m) := by
  obtain ⟨k, hkm, hk⟩ := cj_cover hq hodd hκ hH ht hm hmJ r
  have hq0 : 0 < q := pos_of_one_lt hq
  have hper := lte_period hq hodd hκ hm hmJ
  have hdm : 1 ≤ dq q * m :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (a0_spec hq hodd hH).1 (a0_spec hq hodd hH).2.1) hm
  generalize hG : 2 ^ (dq q * m) = G at hper ⊢
  have hG2 : 2 ≤ G := by
    rw [← hG]
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hdm)
  have hrel : ∀ n, q * cj q t (k + m * (n + 1)) + 1 = G * (q * cj q t (k + m * n) + 1) := by
    intro n
    rw [← hG, ← cj_shift hq hodd hH ht (k + m * n) m]
    congr 2; rw [Nat.mul_succ, Nat.add_assoc]
  -- the class is preserved along k + m n
  have hcls : ∀ n, cj q t (k + m * n) % m = r % m := by
    intro n
    induction n with
    | zero => rw [Nat.mul_zero, Nat.add_zero]; exact hk
    | succ n ih =>
      rw [(shift_congr hq0 (Nat.le_trans (by decide) hG2) (hrel n) hper).1, ih]
  have hR : ∀ j, Reaches q (cj q t j) t := fun j =>
    have h := cj_spec hq hodd hH ht j
    reaches_of_step h.2.2 h.1
  have hpos : ∀ j, 1 ≤ cj q t j := fun j => (cj_spec hq hodd hH ht j).2.1
  -- strict growth: c_{k + m n} ≥ n + 1
  have hgrow : ∀ n, n + 1 ≤ cj q t (k + m * n) := by
    intro n
    induction n with
    | zero => exact hpos _
    | succ n ih =>
      have h := hrel n
      generalize cj q t (k + m * (n + 1)) = c' at h ⊢
      generalize cj q t (k + m * n) = c at h ih
      exact grow_step hG2 h ih
  -- first witness: c_k itself, bounded by 2^{dm} t
  have hfirst : cj q t k ≤ (B + 1) * t * G := by
    have hs := (cj_spec hq hodd hH ht k).1
    have hexp : a0 q t + dq q * k ≤ dq q * m := by
      have h1 := (a0_spec hq hodd hH).2.1
      have h2 : dq q * (k + 1) ≤ dq q * m := Nat.mul_le_mul_left _ hkm
      rw [Nat.mul_succ] at h2; exact exp_le h1 h2
    have hp : 2 ^ (a0 q t + dq q * k) ≤ G := by rw [← hG]; exact Nat.pow_le_pow_right (by decide) hexp
    have h1 : q * cj q t k < G * t := by
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq hs))
        (Nat.mul_le_mul_right t hp)
    have h2 : cj q t k ≤ q * cj q t k := Nat.le_mul_of_pos_left _ hq0
    have h3 : G * t ≤ (B + 1) * t * G := by
      rw [Nat.mul_comm G t, Nat.mul_comm (B + 1) t, Nat.mul_assoc]
      exact Nat.mul_le_mul_left t (Nat.le_mul_of_pos_left G (Nat.succ_pos B))
    exact Nat.le_trans h2 (Nat.le_trans (Nat.le_of_lt h1) h3)
  -- later witnesses: c_{k+m(n+1)} with c_{k+mn} ≤ B is < 2^{dm} (B + 1)
  have hlater : ∀ n, cj q t (k + m * n) ≤ B → cj q t (k + m * (n + 1)) ≤ (B + 1) * t * G := by
    intro n hB
    have h := hrel n
    generalize cj q t (k + m * (n + 1)) = c' at h ⊢
    generalize cj q t (k + m * n) = c at h hB
    have h1 : q * c + 1 ≤ q * (B + 1) := by
      rw [Nat.mul_succ]; exact Nat.add_le_add (Nat.mul_le_mul_left q hB) hq0
    have h2 : q * c' < q * (G * (B + 1)) := by
      have := Nat.mul_le_mul_left G h1
      rw [Nat.mul_left_comm G q, ← h] at this
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this
    have h3 := Nat.le_of_lt (ss_lt_of_mul_lt h2)
    have h4 : G * (B + 1) ≤ (B + 1) * t * G := by
      rw [Nat.mul_comm G (B + 1), Nat.mul_assoc, Nat.mul_comm t G, ← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ ht
    exact Nat.le_trans h3 h4
  -- walk n = 0, 1, …, B until the witness exceeds B
  have hwalk : ∀ n, cj q t (k + m * n) ≤ B ∨
      ∃ w, Reaches q w t ∧ w % m = r % m ∧ B < w ∧ w ≤ (B + 1) * t * G := by
    intro n
    induction n with
    | zero =>
      rcases Nat.lt_or_ge B (cj q t k) with h | h
      · exact Or.inr ⟨_, hR k, hk, h, hfirst⟩
      · rw [Nat.mul_zero, Nat.add_zero]; exact Or.inl h
    | succ n ih =>
      rcases ih with hB | hw
      · rcases Nat.lt_or_ge B (cj q t (k + m * (n + 1))) with h | h
        · exact Or.inr ⟨_, hR _, hcls (n + 1), h, hlater n hB⟩
        · exact Or.inl h
      · exact Or.inr hw
  rcases hwalk B with h | h
  · exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (hgrow B)) (Nat.not_lt.2 h)
  · exact h

end SingleStep

end Collatz
