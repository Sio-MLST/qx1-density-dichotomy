import Collatz.Absorption

/-! Depth Theorem, chain-length part (SUPPLEMENTS_B.md).

    For every t ≥ 1 and n ≥ 0:
      R_q(t) contains a backward chain of n + 1 odd steps
        ⟺ 𝒢_q has a path of length n starting at t mod N_q.
    So the longest odd chain in R_q(t) is exactly one more than the longest 𝒢_q-path
    from t (and 0 when t mod N_q ∉ V_q, since a chain of length 1 already forces
    t ∈ V_q). For a Theorem B target this is the local depth m(t).

    The direction (⇒) is `gpath_of_chain`; (⇐) is new and refines `lift_chain` by
    recording the integer chain it builds. Choice-free. -/

namespace Collatz

section Depth
variable {q : Nat}

/-- The chain ending at x: for m = 0 this says x = t. -/
def ChainTo (q t m : Nat) (w k : Nat → Nat) (x : Nat) : Prop :=
  if m = 0 then x = t else Chain q t m w k ∧ w m = x

/-- Extending a chain by one odd step at its far end. -/
theorem chainTo_extend {t m x c e : Nat} {w k : Nat → Nat} (h : ChainTo q t m w k x)
    (hc : q * c + 1 = 2 ^ e * x) (he : 1 ≤ e) (hco : c % 2 = 1) (hc1 : 1 ≤ c) :
    Chain q t (m + 1) (fun l => if l = m + 1 then c else w l)
      (fun l => if l = m + 1 then e else k l) := by
  unfold ChainTo at h
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte] at h
    subst h
    refine ⟨fun l h1 h2 => ?_, by simp only [↓reduceIte]; exact hc, fun l h1 h2 => ?_⟩
    · have hl : l = 0 + 1 := by omega
      simp only [hl, ↓reduceIte]; exact ⟨hco, hc1⟩
    · exact absurd h2 (by omega)
  · simp only [hm, ↓reduceIte] at h
    obtain ⟨hch, hwx⟩ := h
    have h1ne : ¬ (1 = m + 1) := by omega
    refine ⟨fun l h1 h2 => ?_, ?_, fun l h1 h2 => ?_⟩
    · by_cases hl : l = m + 1
      · simp only [hl, ↓reduceIte]; exact ⟨hco, hc1⟩
      · simp only [hl, ↓reduceIte]; exact hch.1 l h1 (by omega)
    · simp only [h1ne, ↓reduceIte]; exact hch.2.1
    · by_cases hl : l = m
      · subst hl
        have hne : ¬ (l = l + 1) := by omega
        simp only [hne, ↓reduceIte]
        rw [hwx]; exact ⟨hc, he⟩
      · have hne1 : ¬ (l + 1 = m + 1) := by omega
        have hne2 : ¬ (l = m + 1) := by omega
        simp only [hne1, hne2, ↓reduceIte]
        exact hch.2.2 l h1 (by omega)

/-- `lift_chain`, recording the chain: a 𝒢_q-path of length m from t gives x ∈ V_q
    with c₀(x) ≡ Y (mod u_q) at the far end of an explicit chain of m odd steps. -/
theorem lift_chain_rec (hq : 1 < q) (hodd : q % 2 = 1) {t : Nat} (ht : 1 ≤ t) :
    ∀ m z, GPath q m t z → ∀ Y, Y % Dm q m = c0 q z % Dm q m →
      ∃ x w k, 1 ≤ x ∧ Vq q x ∧ c0 q x % uqq q = Y % uqq q ∧ ChainTo q t m w k x
  | 0, z, hP, Y, hY => by
    have hVz : Vq q z := Vq_congr hP.1 hP.2
    have hc := c0_mod_congr hq hodd hP.1 ht hVz (Vq_pos hq hodd hVz) hP.2
    rw [Dm_zero] at hY
    refine ⟨t, fun _ => 0, fun _ => 0, ht, hP.1, ?_, ?_⟩
    · rw [hc, hY]
    · unfold ChainTo; simp only [↓reduceIte]
  | m + 1, z, hP, Y, hY => by
    obtain ⟨c, hc, h1⟩ := GPath_split hq hodd m 1 t z hP
    obtain ⟨z1, hE, hz1z⟩ := h1
    have hVz1 : Vq q z1 := hE.2.1
    have hz11 := Vq_pos hq hodd hVz1
    have hVz := Vq_congr hVz1 hz1z.2
    have hcc := c0_mod_congr hq hodd hVz1 hz11 hVz (Vq_pos hq hodd hVz) hz1z.2
    have hD1 := Dm_dvd q (m + 1)
    have hY' : Y % Dm q (m + 1) = c0 q z1 % Dm q (m + 1) := by
      rw [hY, ← Nat.mod_mod_of_dvd (c0 q z) hD1, ← hcc, Nat.mod_mod_of_dvd _ hD1]
    obtain ⟨X, hX1, hVX, hXD, hXc⟩ := glift_step hq hodd hVz1 hz11 hY'
    have hD0 := Dm_dvd q m
    have hXc' : X % Dm q m = c0 q c % Dm q m := by
      rw [hXD, ← Nat.mod_mod_of_dvd z1 hD0, hE.2.2, Nat.mod_mod_of_dvd _ hD0]
    obtain ⟨x, w, k, hx1, hVx, hcx, hTo⟩ := lift_chain_rec hq hodd ht m c hc X hXc'
    obtain ⟨j, _, hjN⟩ := visit_exists hq hodd hVx.2 hx1 X hcx.symm
    obtain ⟨hcs, hc1, hcodd⟩ := cj_spec hq hodd hVx.2 hx1 j
    have hVx' : Vq q (cj q x j) := Vq_congr hVX hjN.symm
    have hcc' := c0_mod_congr hq hodd hVx' hc1 hVX hX1 hjN
    have he : 1 ≤ a0 q x + dq q * j :=
      Nat.le_trans (a0_spec hq hodd hVx.2).1 (Nat.le_add_right _ _)
    refine ⟨cj q x j, fun l => if l = m + 1 then cj q x j else w l,
      fun l => if l = m + 1 then a0 q x + dq q * j else k l, hc1, hVx', by rw [hcc', hXc], ?_⟩
    unfold ChainTo
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact ⟨chainTo_extend hTo hcs he hcodd hc1, by simp only⟩

/-- Depth Theorem (chain lengths ↔ path lengths). For t ≥ 1 and every n:
    R_q(t) has a backward chain of n + 1 odd steps iff 𝒢_q has a path of length n
    from t mod N_q. -/
theorem depth_exact (hq : 1 < q) (hodd : q % 2 = 1) {t : Nat} (ht : 1 ≤ t) (n : Nat) :
    (∃ w k, Chain q t (n + 1) w k) ↔ ∃ z, GPath q n t z := by
  constructor
  · intro ⟨w, k, hch⟩
    exact gpath_of_chain hq hodd ht hch n (Nat.le_refl _)
  · intro ⟨z, hP⟩
    obtain ⟨x, w, k, hx1, hVx, _, hTo⟩ := lift_chain_rec hq hodd ht n z hP _ rfl
    obtain ⟨hcs, hc1, hcodd⟩ := cj_spec hq hodd hVx.2 hx1 0
    have he : 1 ≤ a0 q x + dq q * 0 :=
      Nat.le_trans (a0_spec hq hodd hVx.2).1 (Nat.le_add_right _ _)
    exact ⟨_, _, chainTo_extend hTo hcs he hcodd hc1⟩

/-- Depth Theorem, the trapped side: for a Theorem B target t, the odd chains in R_q(t)
    have lengths exactly 1, …, L + 1 where L is the longest 𝒢_q-path from t, and L < κ. -/
theorem depth_trapped (hq : 1 < q) (hodd : q % 2 = 1) {t : Nat} (ht : 1 ≤ t)
    (hNoH : NoH q t) (L : Nat) (hL : ∃ z, GPath q L t z)
    (hmax : ∀ n z, GPath q n t z → n ≤ L) :
    L < κq q ∧ (∀ n, (∃ w k, Chain q t (n + 1) w k) ↔ n ≤ L) := by
  obtain ⟨w, k, hch⟩ := (depth_exact hq hodd ht L).2 hL
  refine ⟨depth_bound hq hodd ht hNoH hch, fun n => ⟨fun ⟨w, k, h⟩ => ?_, fun hn => ?_⟩⟩
  · obtain ⟨z, hz⟩ := (depth_exact hq hodd ht n).1 ⟨w, k, h⟩
    exact hmax n z hz
  · exact ⟨w, k, chain_restrict hch (Nat.succ_le_succ hn)⟩

end Depth

end Collatz
