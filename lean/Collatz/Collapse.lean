import Collatz.Depth

/-! Collapse Theorem (SUPPLEMENTS_B.md, Rule 2).

    Let g₀ = gcd(q, u_q), u_q* = u_q / g₀, and let o ≥ 0 with g₀ ∣ 2^o − 1 (for instance
    o = ord_{g₀}(2)). If (2^o − 1)/g₀ is prime to u_q*, then every Theorem B target has
    odd depth at most 1: no backward chain in R_q(t) has two odd steps.

    The hypothesis is the prime-free form of "δ_p = 0 for every p ∣ u_q*": a prime
    p ∣ u_q* divides g₀, and p ∤ (2^o − 1)/g₀ says exactly v_p(2^o − 1) = v_p(g₀) = α_p.

    Proof. With h = 2^o, the map s ↦ h^s is injective on 0 ≤ s < u_q* modulo u_q
    (lifting the exponent at each p ∣ u_q*), hence onto the residues ≡ 1 (mod g₀). So
    any vertex with an out-edge has a successor z' with c₀(z') any prescribed class, in
    particular c₀(z') ≡ c₁; the self-loop at c₁ then gives a path of length κ. -/

namespace Collatz

section Collapse
variable {q : Nat}

/-- g₀ = gcd(q, u_q). -/
def g0q (q : Nat) : Nat := Nat.gcd q (uqq q)

/-- u_q* = u_q / g₀. -/
def ustar (q : Nat) : Nat := uqq q / g0q q

theorem uqq_eq (q : Nat) : uqq q = g0q q * ustar q :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_right q (uqq q))).symm

theorem ustar_pos (hq : 1 < q) (hodd : q % 2 = 1) : 0 < ustar q := by
  have hU := uqq_pos hq hodd
  have e := uqq_eq q
  match Nat.eq_zero_or_pos (ustar q) with
  | Or.inl h => rw [h, Nat.mul_zero] at e; omega
  | Or.inr h => exact h

theorem prime_ustar_dvd_g0 {p : Nat} (hp : IsPrime p) (h : p ∣ ustar q) : p ∣ g0q q := by
  have hU : p ∣ uqq q := Nat.dvd_trans h ⟨g0q q, by rw [Nat.mul_comm]; exact uqq_eq q⟩
  have hq : p ∣ q := isPrime_dvd_pow hp _ (Nat.dvd_trans hU (kappaQ_spec q (uu q)).1)
  exact Nat.dvd_gcd hq hU

/-- Lifting the exponent: u_q ∣ h^n − 1 forces u_q* ∣ n. -/
theorem ustar_dvd (hq : 1 < q) (hodd : q % 2 = 1) {o n : Nat}
    (hgo : g0q q ∣ 2 ^ o - 1) (hδ : Nat.Coprime ((2 ^ o - 1) / g0q q) (ustar q))
    (hn : uqq q ∣ (2 ^ o) ^ n - 1) : ustar q ∣ n := by
  match Nat.eq_zero_or_pos n with
  | Or.inl h0 => rw [h0]; exact Nat.dvd_zero _
  | Or.inr hnpos =>
  have hUs := ustar_pos hq hodd
  have hU := uqq_pos hq hodd
  have hG : 0 < g0q q := Nat.gcd_pos_of_pos_left _ (by omega)
  rw [pprod_eq (n := ustar q) hUs (qprimes (ustar q)) (qprimes_nodup _) (qprimes_prime hUs)
    (fun r hr hd => (mem_qprimes hUs).2 ⟨hr, hd⟩)]
  refine pprod_dvd _ (qprimes_nodup _) (qprimes_prime hUs) (fun p hpL => ?_)
  have hp := ((mem_qprimes hUs).1 hpL).1
  have hpU := ((mem_qprimes hUs).1 hpL).2
  have hp1 : 1 < p := by have := hp.1; omega
  have hpG := prime_ustar_dvd_g0 hp hpU
  have hpodd : p % 2 = 1 := by
    have hpq : p ∣ q := Nat.dvd_trans hpG (Nat.gcd_dvd_left _ _)
    exact odd_of_dvd_odd hpq hodd
  generalize hc : (2 ^ o - 1) / g0q q = c at hδ
  have hhc : 2 ^ o - 1 = g0q q * c := by rw [← hc]; exact (Nat.mul_div_cancel' hgo).symm
  have hpc : ¬ p ∣ c := fun hd => by
    have := Nat.dvd_gcd hd hpU
    rw [hδ] at this
    have := Nat.le_of_dvd (by omega) this; omega
  have hvG := val_vp hp1 hG
  have ha := one_le_vp hp1 hG hpG
  have hv0 : Val p 0 c := ⟨by simp, by simpa using hpc⟩
  have hvx : Val p (vp p (g0q q)) (2 ^ o - 1) := by
    have := val_mul hp hvG hv0; rw [Nat.add_zero] at this; rw [hhc]; exact this
  obtain ⟨k, hk⟩ : ∃ k, vp p (g0q q) = k + 1 := ⟨vp p (g0q q) - 1, by omega⟩
  rw [hk] at hvx
  have hL := lemma1_val hp hpodd hvx hnpos
  have h1o : 1 + (2 ^ o - 1) = 2 ^ o := by have := Nat.one_le_two_pow (n := o); omega
  rw [h1o] at hL
  have hvU : Val p (k + 1 + vp p (ustar q)) (uqq q) := by
    rw [uqq_eq, ← hk]; exact val_mul hp hvG (val_vp hp1 hUs)
  have hle : vp p (ustar q) ≤ vp p n := by
    match Nat.lt_or_ge (vp p n) (vp p (ustar q)) with
    | Or.inr h => exact h
    | Or.inl h =>
      exfalso
      apply hL.2
      exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.dvd_trans hvU.1 hn)
  exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (val_vp hp1 hnpos).1

theorem coprime_two_uqq (hq : 1 < q) (hodd : q % 2 = 1) : Nat.Coprime 2 (uqq q) := by
  have hU : uqq q % 2 = 1 := by
    have h := Nat.dvd_trans ⟨g0q q * ustar q / uqq q, by
      rw [← uqq_eq, Nat.div_self (uqq_pos hq hodd), Nat.mul_one]⟩ (kappaQ_spec q (uu q)).1
    exact odd_of_dvd_odd h (by rw [Nat.pow_mod, hodd, Nat.one_pow])
  show Nat.gcd 2 (uqq q) = 1
  rw [Nat.gcd_rec, hU]; rfl

theorem nodup_map_on' {f : Nat → Nat} : ∀ {l : List Nat},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on' (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hnd'.2⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
    have := h b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    exact hnd'.1 (this ▸ hb)

theorem cl_one_add_sub {n : Nat} (h : 0 < n) : 1 + (n - 1) = n := by omega
theorem cl_of_sub {x y : Nat} (h1 : 1 ≤ x) (h : x - 1 = y) : x = 1 + y := by omega
theorem cl_sub_absurd {a b c : Nat} (h1 : a ≤ b - c) (h2 : b < a) : False := by omega
theorem cl_mod_zero {g : Nat} (hG : 0 < g) (h : 0 = 1 % g) : g = 1 := by
  match Nat.lt_or_ge 1 g with
  | Or.inl h' => rw [Nat.mod_eq_of_lt h'] at h; exact absurd h (by decide)
  | Or.inr h' => exact Nat.le_antisymm h' hG
theorem cl_lt_mul {x g j U : Nat} (hj : x - 1 = g * j) (hx : x < U) (hpos : 0 < x) : g * j < U := by
  omega
theorem cl_len {a b : Nat} (h1 : a ≤ b) (h2 : b + 1 = a) : False := by omega
theorem cl_A1 {a1 A o s : Nat} (h : 1 ≤ a1) (hA : a1 + o * s = A) : 1 ≤ A := by omega
theorem cl_a_le {A d a : Nat} (hm : (A - 1) % d < d) (ha : (A - 1) % d + 1 = a) : a ≤ d := by omega
theorem cl_Aa {A d a : Nat} (hA1 : 1 ≤ A) (hdm : d * ((A - 1) / d) + (A - 1) % d = A - 1)
    (ha : (A - 1) % d + 1 = a) : A = a + d * ((A - 1) / d) := by omega

theorem cl_lt_of_mul_lt {g j U : Nat} (h : g * j < g * U) : j < U :=
  match Nat.lt_or_ge j U with
  | Or.inl h' => h'
  | Or.inr h' => absurd h (Nat.not_lt.2 (Nat.mul_le_mul_left g h'))

/-- Surjectivity: for r' a unit mod u_q with r' ≡ 1 (mod g₀), the values r'·h^s cover
    every class modulo u_q that is ≡ 1 (mod g₀). -/
theorem cover_classes (hq : 1 < q) (hodd : q % 2 = 1) {o r W : Nat}
    (hgo : g0q q ∣ 2 ^ o - 1) (hδ : Nat.Coprime ((2 ^ o - 1) / g0q q) (ustar q))
    (hr : Nat.Coprime r (uqq q)) (hrg : r % g0q q = 1 % g0q q) (hW : W % g0q q = 1 % g0q q) :
    ∃ s, s < ustar q ∧ r * (2 ^ o) ^ s % uqq q = W % uqq q := by
  have hU := uqq_pos hq hodd
  have hUs := ustar_pos hq hodd
  have hG : 0 < g0q q := Nat.gcd_pos_of_pos_left _ (Nat.lt_trans Nat.zero_lt_one hq)
  have hGU : g0q q ∣ uqq q := Nat.gcd_dvd_right _ _
  have hh : 2 ^ o % g0q q = 1 % g0q q := by
    have := Nat.one_le_two_pow (n := o)
    obtain ⟨j, hj⟩ := hgo
    have e : 2 ^ o = 1 + g0q q * j := cl_of_sub this hj
    rw [e, Nat.add_mul_mod_self_left]
  -- every value is ≡ 1 mod g₀
  have hval : ∀ s, r * (2 ^ o) ^ s % uqq q % g0q q = 1 % g0q q := by
    intro s
    rw [Nat.mod_mod_of_dvd _ hGU, Nat.mul_mod, hrg, pow_mod_one _ _ s hh, ← Nat.mul_mod,
      Nat.one_mul]
  let f := fun s => r * (2 ^ o) ^ s % uqq q
  -- injectivity on s < u_q*
  have hinj : ∀ s1 s2, s1 < s2 → s2 < ustar q → f s1 ≠ f s2 := by
    intro s1 s2 h12 h2 heq
    have hcop : Nat.Coprime (r * (2 ^ o) ^ s1) (uqq q) :=
      Nat.Coprime.mul_left hr (Nat.Coprime.pow_left _ (Nat.Coprime.pow_left _ (coprime_two_uqq hq hodd)))
    have e : r * (2 ^ o) ^ s2 = r * (2 ^ o) ^ s1 * ((2 ^ o) ^ (s2 - s1)) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; exact (Nat.add_sub_cancel' (Nat.le_of_lt h12)).symm
    have hge : 1 ≤ (2 ^ o) ^ (s2 - s1) := Nat.pow_pos (Nat.two_pow_pos o)
    have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
    have e2 : r * (2 ^ o) ^ s2 - r * (2 ^ o) ^ s1 =
        r * (2 ^ o) ^ s1 * ((2 ^ o) ^ (s2 - s1) - 1) := by
      rw [e, Nat.mul_sub, Nat.mul_one]
    rw [e2] at hd
    have hd' := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hcop) hd
    exact cl_sub_absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt h12) (ustar_dvd hq hodd hgo hδ hd')) h2
  -- pigeonhole
  match (inferInstance : Decidable (∃ s, s < ustar q ∧ f s = W % uqq q)) with
  | isTrue h => exact h
  | isFalse hno =>
  exfalso
  have hne : ∀ s, s < ustar q → f s ≠ W % uqq q := fun s hs h => hno ⟨s, hs, h⟩
  let M := (List.range (ustar q)).map (fun j => (1 + g0q q * j) % uqq q)
  have hmemM : ∀ x, x < uqq q → x % g0q q = 1 % g0q q → x ∈ M := by
    intro x hx hxg
    rw [List.mem_map]
    match Nat.eq_zero_or_pos x with
    | Or.inl h0 =>
      subst h0
      have hg1 : g0q q = 1 := by
        rw [Nat.zero_mod] at hxg
        exact cl_mod_zero hG hxg
      refine ⟨ustar q - 1, List.mem_range.2 (Nat.sub_lt hUs Nat.one_pos), ?_⟩
      have e := uqq_eq q
      rw [hg1, Nat.one_mul] at e ⊢
      rw [e, cl_one_add_sub hUs, Nat.mod_self]
    | Or.inr hpos =>
      have hd : g0q q ∣ x - 1 :=
        Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [hxg]))
      obtain ⟨j, hj⟩ := hd
      have e := uqq_eq q
      refine ⟨j, List.mem_range.2 ?_, ?_⟩
      · have : g0q q * j < g0q q * ustar q := by rw [← e]; exact cl_lt_mul hj hx hpos
        exact cl_lt_of_mul_lt this
      · rw [← hj, cl_one_add_sub hpos, Nat.mod_eq_of_lt hx]
  have hWin : W % uqq q ∈ M :=
    hmemM _ (Nat.mod_lt _ hU) (by rw [Nat.mod_mod_of_dvd _ hGU]; exact hW)
  let L := (List.range (ustar q)).map f
  have hLnd : L.Nodup := by
    refine nodup_map_on' ?_ (nodup_range' _)
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    match Nat.lt_trichotomy x y with
    | Or.inl h => exact absurd hxy (hinj x y h hy)
    | Or.inr (Or.inl h) => exact h
    | Or.inr (Or.inr h) => exact absurd hxy.symm (hinj y x h hx)
  have hsub : ∀ x ∈ L, x ∈ rem (W % uqq q) M := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact mem_rem (hne s (List.mem_range.1 hs)) (hmemM _ (Nat.mod_lt _ hU) (hval s))
  have h1 := nodup_length_le _ hLnd hsub
  have h2 := rem_length hWin
  simp only [L, M, List.length_map, List.length_range] at h1 h2
  exact cl_len h1 h2

/-- Key step: if z ∈ V_q has an out-edge, then for every Y it has a successor z' with
    c₀(z') ≡ Y (mod u_q). -/
theorem successor_any (hq : 1 < q) (hodd : q % 2 = 1) {o z z1 : Nat}
    (hgo : g0q q ∣ 2 ^ o - 1) (hδ : Nat.Coprime ((2 ^ o - 1) / g0q q) (ustar q))
    (hz : Vq q z) (hz1 : Vq q z1) (hE : z1 % uqq q = c0 q z % uqq q) (Y : Nat) :
    ∃ z', Edge q z z' ∧ c0 q z' % uqq q = Y % uqq q := by
  have hU := uqq_pos hq hodd
  have hd1 : 1 ≤ dq q := (dq_isOrder2 hq hodd).1
  have hGq : g0q q ∣ q := Nat.gcd_dvd_left _ _
  have hGU : g0q q ∣ uqq q := Nat.gcd_dvd_right _ _
  have hUN : uqq q ∣ Nqq q := Nat.dvd_mul_left _ _
  have hqN : q ∣ Nqq q := Nat.dvd_mul_right _ _
  have hsp := a0_spec hq hodd hz1.2
  generalize ha1 : a0 q z1 = a1 at hsp
  -- r' = 2^{a₁} z₁
  have hrg : 2 ^ a1 * z1 % g0q q = 1 % g0q q := by
    rw [← Nat.mod_mod_of_dvd _ hGq, hsp.2.2.1, Nat.mod_mod_of_dvd _ hGq]
  have hrc : Nat.Coprime (2 ^ a1 * z1) (uqq q) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (coprime_two_uqq hq hodd))
      (Nat.Coprime.coprime_dvd_right hUN hz1.1)
  have hWg : (q * Y + 1) % g0q q = 1 % g0q q := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hGq (Nat.dvd_mul_right q Y)),
      Nat.zero_add, Nat.mod_mod]
  obtain ⟨s, _, hs⟩ := cover_classes hq hodd hgo hδ hrc hrg hWg
  -- exponent A = a₁ + o s, reduced to a ∈ [1, d]
  generalize hA : a1 + o * s = A
  have hA1 : 1 ≤ A := cl_A1 hsp.1 hA
  generalize hadef : (A - 1) % dq q + 1 = a
  have ha1d : 1 ≤ a := by rw [← hadef]; exact Nat.succ_pos _
  have hadd : a ≤ dq q := cl_a_le (Nat.mod_lt (A - 1) hd1) hadef
  have hAa : A = a + dq q * ((A - 1) / dq q) := by
    exact cl_Aa hA1 (Nat.div_add_mod (A - 1) (dq q)) hadef
  have hpowA : 2 ^ A % Nqq q = 2 ^ a % Nqq q := by rw [hAa]; exact pow_Nqq_of_dvd hq hodd a
  -- 2^a z₁ ≡ qY + 1 (mod u_q)
  have hkey : 2 ^ a * z1 % uqq q = (q * Y + 1) % uqq q := by
    have e : 2 ^ a1 * z1 * (2 ^ o) ^ s = 2 ^ A * z1 := by
      rw [← hA, ← Nat.pow_mul, Nat.pow_add]; ac_rfl
    rw [e] at hs
    rw [← hs, Nat.mul_mod, ← Nat.mod_mod_of_dvd (2 ^ a) hUN, ← hpowA, Nat.mod_mod_of_dvd _ hUN,
      ← Nat.mul_mod]
  -- 2^a · 2^{a(d−1)} ≡ 1 (mod N_q)
  have hinvN : 2 ^ a * 2 ^ (a * (dq q - 1)) % Nqq q = 1 % Nqq q := by
    have e : 2 ^ a * 2 ^ (a * (dq q - 1)) = (2 ^ dq q) ^ a := by
      rw [← Nat.pow_add, ← Nat.pow_mul]; congr 1
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm (dq q) a]
      exact Nat.add_sub_cancel' (Nat.le_mul_of_pos_right a hd1)
    rw [e]; exact pow_mod_one _ _ _ (pow_d_mod_Nqq hq hodd)
  have hinvU : 2 ^ a * 2 ^ (a * (dq q - 1)) % uqq q = 1 % uqq q := by
    rw [← Nat.mod_mod_of_dvd _ hUN, hinvN, Nat.mod_mod_of_dvd _ hUN]
  have hinvq : 2 ^ a * 2 ^ (a * (dq q - 1)) % q = 1 % q := by
    rw [← Nat.mod_mod_of_dvd _ hqN, hinvN, Nat.mod_mod_of_dvd _ hqN]
  have hWq : (q * Y + 1) % q = 1 % q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  generalize hz'def : 2 ^ (a * (dq q - 1)) * (q * Y + 1) = z'
  have hz'q : z' % q = 2 ^ (a * (dq q - 1)) % q := by
    rw [← hz'def, Nat.mul_mod, Nat.add_comm, Nat.add_mul_mod_self_left, ← Nat.mul_mod, Nat.mul_one]
  have hVz' : Vq q z' :=
    ⟨coprime_Nqq_of_coprime hq (coprime_of_mod_pow2 hodd hz'q), _, hz'q⟩
  have hz'1 := Vq_pos hq hodd hVz'
  have ha0 : a0 q z' = a := by
    refine ((a0_spec hq hodd hVz'.2).2.2.2 a ha1d hadd ?_).symm
    rw [← hz'def, ← Nat.mul_assoc, Nat.mul_mod, hinvq, hWq, ← Nat.mul_mod, Nat.one_mul]
  refine ⟨z', ⟨hz, hVz', ?_⟩, ?_⟩
  · -- z' ≡ z₁ ≡ c₀(z) (mod u_q)
    rw [← hE, ← hz'def, Nat.mul_mod, ← hkey, ← Nat.mul_mod, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ (a * (dq q - 1))) (2 ^ a), Nat.mul_mod, hinvU, ← Nat.mul_mod, Nat.one_mul]
  · have hc := c0_spec hq hodd hVz' hz'1
    rw [ha0] at hc
    have hN : (q * c0 q z' + 1) % Nqq q = (q * Y + 1) % Nqq q := by
      rw [hc, ← hz'def, ← Nat.mul_assoc, Nat.mul_mod, hinvN, ← Nat.mul_mod, Nat.one_mul]
    rw [Nat.add_comm _ 1, Nat.add_comm _ 1] at hN
    have h2 := mod_eq_of_add_mod_eq hN
    rw [Nqq_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
    exact Nat.eq_of_mul_eq_mul_left (Nat.lt_trans Nat.zero_lt_one hq) h2

/-- Collapse Theorem (Rule 2). If g₀ ∣ 2^o − 1 and (2^o − 1)/g₀ is prime to u_q*,
    then every backward chain in R_q(t) of a Theorem B target t has at most one odd
    step: κ_trap(q) ≤ 1. -/
theorem collapse (hq : 1 < q) (hodd : q % 2 = 1) {o : Nat}
    (hgo : g0q q ∣ 2 ^ o - 1) (hδ : Nat.Coprime ((2 ^ o - 1) / g0q q) (ustar q))
    {t : Nat} (ht : 1 ≤ t) (hNoH : NoH q t) {m : Nat} {w k : Nat → Nat}
    (hch : Chain q t m w k) : m ≤ 1 := by
  match Nat.lt_or_ge 1 m with
  | Or.inr h => exact h
  | Or.inl h =>
    exfalso
    obtain ⟨z, z1, hE, _⟩ := gpath_of_chain hq hodd ht hch 1 h
    have hd1 : 1 ≤ dq q := (dq_isOrder2 hq hodd).1
    have hVc := ca_Vq hq hodd (Nat.le_refl 1) hd1
    obtain ⟨z', hE1, hc⟩ :=
      successor_any hq hodd hgo hδ hE.1 hE.2.1 hE.2.2 (ca q 1)
    have hP2 : GPath q 2 t (ca q 1) :=
      ⟨z', hE1, ca q 1, ⟨hE1.2.1, hVc, hc.symm⟩, hVc, rfl⟩
    have hP := GPath_trans hq hodd 2 (κq q) t _ _ hP2 (ca_gpath_loop hq hodd (Nat.le_refl 1) hd1 _)
    obtain ⟨c, hc'⟩ := prop1_two_to_three_long hq hodd (Nat.le_add_left _ _) hP
    obtain ⟨x, hR, hH, _⟩ := prop1_three_to_one hq hodd ht ⟨c, hc'⟩
    exact hNoH x hR hH

end Collapse

end Collatz
