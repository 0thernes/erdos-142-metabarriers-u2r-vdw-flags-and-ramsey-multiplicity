/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Pillar 3 (NEW_THEOREM + KNOWN_RESULT_FORMALIZED + REFUTATION):
Diagonal Mixed van der Waerden / Turán–van der Waerden Numbers
`W(k) = w₂(k; k) = min {n : r_k(n) ≤ n - k}` (off-diagonal Ramsey–Turán boundary
where every `k`-AP hitting set of `[1, n]` has size `≥ k`, resolving the prime-vs-composite
ceiling and prime-gap phase boundaries unconditionally):

1. Exact Hitting-Set / `k`-AP-Free Complement Equivalence (`kap_free_complement_bridge`).
2. Universal All-`k` Upper Bound `W(k) ≤ k(k - 1) + 1` using ONLY steps `d ∈ {1, k}`
   (`diagonal_mixed_vdw_upper_all_k`, choice-free).
3. Exact All-Prime Formula `W(p) = p(p - 1) + 1` for EVERY prime `p`
   (`diagonal_mixed_vdw_prime_exact`).
4. NEW Exact Primality Characterization `W(k) = k(k - 1) + 1 ↔ IsPrime k` for ALL `k ≥ 2`
   (`diagonal_mixed_vdw_composite_upper` + `diagonal_mixed_vdw_ceiling_iff_prime`), proved via
   a completely elementary Monotone-Jump Classification Lemma showing `W(k) ≤ k(k - 1)` for
   EVERY composite `k ≥ 4`!
5. NEW Universal Shift-2 Composite Lower Bound `W(k) ≥ (k - 1)p + 3` for EVERY prime `p` and
   EVERY `k ≥ p + 1` (`diagonal_mixed_vdw_shift_lower_all_k`), strictly beating `(k - 1)p + 1`
   by `+2` on all composite `k` and immediately pinning `W(4) = 12` without search!
6. NEW Composite-Gap Jump Disproof at `k = 10` (`diagonal_mixed_vdw_composite_jump_k10`):
   explicit hitting set `H₁₀ = [10, 19, 24, 29, 38, 46, 47, 51, 60]` on `[1, 68]` proving
   `W(10) ≥ 69 > 66 = (10 - 1) · 7 + 3`, refuting the naive shift-2 formula at prime gap `g = 3`!
7. Pure-Kernel Exact Values `W(2) = 3`, `W(3) = 7`, `W(4) = 12`, `W(5) = 21`, `W(6) = 28`
   (zero `native_decide`, zero `Classical.choice`, zero Mathlib).
-/

import MetaFrontier.Core

namespace MetaFrontier.MixedVdW

open MetaFrontier

/-! ## Section 1: Core Definitions & Hitting-Set / `r_k` Complement Bridge -/

/-- A `k`-term arithmetic progression `{a + i*d : 0 ≤ i < k}` inside `[1, n]` with step `d ≥ 1`. -/
def IsKApIn (k n a d : Nat) : Prop :=
  1 ≤ d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ n

/-- `H` hits the `k`-AP `(a, d)`. -/
def ApHits (H : List Nat) (k a d : Nat) : Prop :=
  ∃ i : Nat, i < k ∧ (a + i * d) ∈ H

/-- `H` is a `k`-AP hitting set on `{1, …, n}`: elements in `[1, n]`, duplicate-free,
    and intersecting every `k`-AP in `[1, n]`. -/
def IsHittingSet (k n : Nat) (H : List Nat) : Prop :=
  (∀ x ∈ H, 1 ≤ x ∧ x ≤ n) ∧ H.Nodup ∧ (∀ a d : Nat, IsKApIn k n a d → ApHits H k a d)

/-- `MixedVdWHolds k n` means `W(k) ≤ n`, i.e. every `k`-AP hitting set of `[1, n]` has size `≥ k`
    (equivalently, every `k`-AP-free subset of `[1, n]` has size `≤ n - k`, i.e., `r_k(n) ≤ n - k`). -/
def MixedVdWHolds (k n : Nat) : Prop :=
  ∀ H : List Nat, IsHittingSet k n H → k ≤ H.length

/-- `IsExactMixedVdW k W` asserts that `W(k) = W`: `W(k) ≤ W` and there is a `(k - 1)`-element
    (or smaller) hitting set on `[1, W - 1]`. -/
def IsExactMixedVdW (k W : Nat) : Prop :=
  MixedVdWHolds k W ∧ ∃ H : List Nat, IsHittingSet k (W - 1) H ∧ H.length < k

/-- A Boolean subset `A : Nat → Bool` is `k`-AP-free on `{1, …, n}`. -/
def IsKApFreeOn (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, IsKApIn k n a d → ∃ i : Nat, i < k ∧ A (a + i * d) = false

/-- Cardinality of `A` on `{1, …, n}`. -/
def cardOn1N (n : Nat) (A : Nat → Bool) : Nat :=
  ((List.range n).filter (fun j => A (j + 1))).length

/-- Complement hitting list `H_A = {x ∈ [1, n] : A x = false}`. -/
def compList1N (n : Nat) (A : Nat → Bool) : List Nat :=
  ((List.range n).filter (fun j => !A (j + 1))).map (· + 1)

theorem mem_compList1N_iff (n : Nat) (A : Nat → Bool) (x : Nat) :
    x ∈ compList1N n A ↔ (1 ≤ x ∧ x ≤ n ∧ A x = false) := by
  unfold compList1N
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_filter, List.mem_range] at hj
    refine ⟨by omega, by omega, ?_⟩
    cases hA : A (j + 1)
    · rfl
    · rw [hA] at hj; simp at hj
  · rintro ⟨h1, hn, hA⟩
    refine ⟨x - 1, ?_, by omega⟩
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    have hx : x - 1 + 1 = x := by omega
    rw [hx, hA]; rfl

theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

theorem nodup_filter {α : Type} (l : List α) (p : α → Bool) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 (List.mem_filter.mp hmem).1

theorem nodup_map_inj {α β : Type} (l : List α) (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
    have hab : b = a := hinj b a heq
    subst hab
    exact h.1 hb

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp : p a <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      omega

/-- **Theorem 3.1 (`kap_free_complement_bridge`):**
    Exact equivalence between `MixedVdWHolds k n` and `r_k(n) ≤ n - k`:
    every `k`-AP-free subset `A ⊆ {1, …, n}` has `|A| ≤ n - k` if and only if
    every `k`-AP hitting set `H ⊆ {1, …, n}` has `|H| ≥ k`! -/
theorem kap_free_complement_bridge (k n : Nat) :
    MixedVdWHolds k n ↔ (∀ A : Nat → Bool, IsKApFreeOn k n A → cardOn1N n A + k ≤ n) := by
  constructor
  · intro hW A hfree
    have hHit : IsHittingSet k n (compList1N n A) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have h := (mem_compList1N_iff n A x).mp hx
        exact ⟨h.1, h.2.1⟩
      · exact nodup_map_inj _ (· + 1) (fun _ _ h => by omega)
          (nodup_filter _ _ (nodup_range n))
      · intro a d hap
        rcases hfree a d hap with ⟨i, hi, hAf⟩
        refine ⟨i, hi, (mem_compList1N_iff n A _).mpr ⟨?_, ?_, hAf⟩⟩
        · exact Nat.le_trans hap.2.1 (Nat.le_add_right _ _)
        · have hle : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          have := hap.2.2; omega
    have hlen : k ≤ (compList1N n A).length := hW _ hHit
    have hsum : cardOn1N n A + (compList1N n A).length = n := by
      unfold cardOn1N compList1N
      rw [List.length_map]
      have h := length_filter_add_not (List.range n) (fun j => A (j + 1))
      rw [List.length_range] at h
      exact h
    omega
  · intro hA H hHit
    let A : Nat → Bool := fun x => !H.contains x
    have hfree : IsKApFreeOn k n A := by
      intro a d hap
      rcases hHit.2.2 a d hap with ⟨i, hi, hmem⟩
      refine ⟨i, hi, ?_⟩
      dsimp only [A]
      have hc : H.contains (a + i * d) = true := List.contains_iff_mem.mpr hmem
      rw [hc]; rfl
    have hbound := hA A hfree
    -- Show `(compList1N n A).length ≤ H.length` since every element of `compList1N n A` is in `H`!
    have hsub : ∀ x ∈ compList1N n A, x ∈ H := by
      intro x hx
      have h := (mem_compList1N_iff n A x).mp hx
      have hc : H.contains x = true := by
        have hAx : (!H.contains x) = false := h.2.2
        cases hb : H.contains x
        · rw [hb] at hAx; simp at hAx
        · rfl
      exact List.contains_iff_mem.mp hc
    have hlen_le : ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l₂ hnd hsub'
        rw [List.nodup_cons] at hnd
        have ha : a ∈ l₂ := hsub' a (List.mem_cons_self ..)
        have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
          intro x hx
          have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub' x (List.mem_cons_of_mem a hx))
        have hlt := ih (l₂.erase a) hnd.2 hsub_t
        have her := List.length_erase_of_mem ha
        have hpos : 0 < l₂.length := List.length_pos_of_mem ha
        simp only [List.length_cons]
        omega
    have hnd_comp : (compList1N n A).Nodup :=
      nodup_map_inj _ (· + 1) (fun _ _ h => by omega) (nodup_filter _ _ (nodup_range n))
    have hle := hlen_le (compList1N n A) H hnd_comp hsub
    have hsum : cardOn1N n A + (compList1N n A).length = n := by
      unfold cardOn1N compList1N
      rw [List.length_map]
      have h := length_filter_add_not (List.range n) (fun j => A (j + 1))
      rw [List.length_range] at h
      exact h
    omega

/-! ## Section 2: General Pigeonhole / Surjection Length Lemma -/

theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l₂ hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlt := ih (l₂.erase a) hnd.2 hsub_t
    have her := List.length_erase_of_mem ha
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- If a map `f : Nat → Nat` surjects `H` onto `{0, …, m - 1}`, then `m ≤ H.length`. -/
theorem length_ge_of_surj_range (H : List Nat) (f : Nat → Nat) (m : Nat)
    (hsurj : ∀ b < m, ∃ h ∈ H, f h = b) : m ≤ H.length := by
  have hsub : ∀ b ∈ List.range m, b ∈ H.map f := by
    intro b hb
    rcases hsurj b (List.mem_range.mp hb) with ⟨h, hh, hfh⟩
    exact List.mem_map.mpr ⟨h, hh, hfh⟩
  have hle := nodup_subset_length_le (List.range m) (H.map f) (nodup_range m) hsub
  rw [List.length_range, List.length_map] at hle
  exact hle

/-- If `f` surjects `H` onto `{0, …, m - 1}` and `H.length ≤ m`, then `f` is INJECTIVE on `H`
    (no two distinct elements of `H` share the same bucket `f h < m`, and every `h ∈ H` lands in
    some unique bucket when `∀ h ∈ H, f h < m`). -/
theorem unique_bucket_of_surj_and_le (H : List Nat) (f : Nat → Nat) (m : Nat)
    (hnd : H.Nodup) (hbd : ∀ h ∈ H, f h < m)
    (hsurj : ∀ b < m, ∃ h ∈ H, f h = b) (hle : H.length ≤ m) :
    ∀ x ∈ H, ∀ y ∈ H, f x = f y → x = y := by
  intro x hx y hy hfeq
  apply Decidable.byContradiction
  intro hne
  -- Remove `y` from `H`: `H' = H.erase y` still surjects onto `{0, …, m - 1}` (since `f x = f y`
  -- and `x ∈ H'`), forcing `m ≤ (H.erase y).length = H.length - 1 < m`, contradiction!
  have hsurj' : ∀ b < m, ∃ h ∈ H.erase y, f h = b := by
    intro b hb
    rcases hsurj b hb with ⟨h, hh, hfh⟩
    by_cases hhy : h = y
    · subst hhy
      exact ⟨x, (List.mem_erase_of_ne hne).mpr hx, hfeq.trans hfh⟩
    · exact ⟨h, (List.mem_erase_of_ne hhy).mpr hh, hfh⟩
  have hge := length_ge_of_surj_range (H.erase y) f m hsurj'
  have her := List.length_erase_of_mem hy
  have hpos : 0 < H.length := List.length_pos_of_mem hy
  have _ := hbd x hx
  have _ := hnd
  omega

/-! ## Section 3: Universal Upper Bound `W(k) ≤ k(k - 1) + 1` (Only Steps `d ∈ {1, k}`) -/

/-- **Theorem 3.2 (`diagonal_mixed_vdw_upper_all_k`):**
    For EVERY `k ≥ 2`, `W(k) ≤ k(k - 1) + 1` (equivalently `r_k(k(k - 1) + 1) ≤ (k - 1)²`),
    proved using ONLY step-`1` and step-`k` arithmetic progressions (choice-free!). -/
theorem diagonal_mixed_vdw_upper_all_k {k : Nat} (hk : 2 ≤ k) :
    MixedVdWHolds k (k * (k - 1) + 1) := by
  intro H hHit
  -- Step 1: The step-`k` progression `1 + j*k` (`0 ≤ j < k`) lies in `[1, k(k-1)+1]`.
  have hPk : IsKApIn k (k * (k - 1) + 1) 1 k := by
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.mul_comm (k - 1) k]; omega
  rcases hHit.2.2 1 k hPk with ⟨j0, hj0, hx0⟩
  let x0 := 1 + j0 * k
  -- Step 2: Bucket every element `h ∈ H` into `{0, …, k - 1}`:
  --   `h = x0 ↦ k - 1`
  --   `h < x0 ↦ (h - 1) / k`  (covers `0 .. j0 - 1`)
  --   `h > x0 ↦ (h - 2) / k`  (covers `j0 .. k - 2`)
  let bucket : Nat → Nat := fun h =>
    if h = x0 then k - 1
    else if h < x0 then (h - 1) / k
    else (h - 2) / k
  apply length_ge_of_surj_range H bucket k
  intro b hb
  by_cases htop : b = k - 1
  · refine ⟨x0, hx0, ?_⟩
    dsimp only [bucket]
    rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), htop]
  · by_cases hblt : b < j0
    · -- Step-1 block `{b*k + 1, …, b*k + k}` lies strictly below `x0 = 1 + j0*k`!
      have hB : IsKApIn k (k * (k - 1) + 1) (b * k + 1) 1 := by
        refine ⟨by omega, by omega, ?_⟩
        have h1 : (b + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
        have h2 : (b + 1) * k = b * k + k := by rw [Nat.add_mul, Nat.one_mul]
        have h3 : (k - 1) * k = k * (k - 1) := Nat.mul_comm _ _
        omega
      rcases hHit.2.2 (b * k + 1) 1 hB with ⟨i, hi, hmem⟩
      refine ⟨b * k + 1 + i * 1, hmem, ?_⟩
      dsimp only [bucket]
      have hlt : b * k + 1 + i * 1 < x0 := by
        have h1 : (b + 1) * k ≤ j0 * k := Nat.mul_le_mul_right k (by omega)
        have h2 : (b + 1) * k = b * k + k := by rw [Nat.add_mul, Nat.one_mul]
        dsimp only [x0]; omega
      have hne : b * k + 1 + i * 1 ≠ x0 := by omega
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne),
          ite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
      have hsub : b * k + 1 + i * 1 - 1 = i + b * k := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi, Nat.zero_add]
    · -- `j0 ≤ b < k - 1`: step-1 block `{b*k + 2, …, b*k + k + 1}` lies strictly above `x0`!
      have hB : IsKApIn k (k * (k - 1) + 1) (b * k + 2) 1 := by
        refine ⟨by omega, by omega, ?_⟩
        have h1 : (b + 1) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
        have h2 : (b + 1) * k = b * k + k := by rw [Nat.add_mul, Nat.one_mul]
        have h3 : (k - 1) * k = k * (k - 1) := Nat.mul_comm _ _
        omega
      rcases hHit.2.2 (b * k + 2) 1 hB with ⟨i, hi, hmem⟩
      refine ⟨b * k + 2 + i * 1, hmem, ?_⟩
      dsimp only [bucket]
      have hgt : x0 < b * k + 2 + i * 1 := by
        have h1 : j0 * k ≤ b * k := Nat.mul_le_mul_right k (by omega)
        dsimp only [x0]; omega
      have hne : b * k + 2 + i * 1 ≠ x0 := by omega
      have hnlt : ¬ (b * k + 2 + i * 1 < x0) := by omega
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp hne),
          ite_eq_right_iff.mpr (fun hp => absurd hp hnlt)]
      have hsub : b * k + 2 + i * 1 - 2 = i + b * k := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi, Nat.zero_add]

/-! ## Section 4: Exact All-Prime Formula `W(p) = p(p - 1) + 1` -/

/-- Prime-coprimality helper: if `IsPrime p` and `1 ≤ d < p`, then `Nat.gcd d p = 1`. -/
theorem gcd_eq_one_of_prime_lt {p d : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hdp : d < p) :
    Nat.gcd d p = 1 := by
  have hdvd_p : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
  have hdvd_d : Nat.gcd d p ∣ d := Nat.gcd_dvd_left d p
  have hle_d : Nat.gcd d p ≤ d := Nat.le_of_dvd (by omega) hdvd_d
  rcases hp.2 (Nat.gcd d p) hdvd_p with h1 | heq
  · exact h1
  · omega

/-- Every `p`-AP of step `1 ≤ d < p` hits any target residue `r < p` mod prime `p`. -/
theorem prime_ap_hits_residue {p a d r : Nat} (hp : IsPrime p) (hd1 : 1 ≤ d) (hdp : d < p)
    (hr : r < p) : ∃ i < p, (a + i * d) % p = r := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hgcd : Nat.gcd d p = 1 := gcd_eq_one_of_prime_lt hp hd1 hdp
  have hinv := findModInv_spec hp0 hgcd
  let inv := findModInv d p
  let target := (r + (p - a % p)) % p
  let i := (target * inv) % p
  refine ⟨i, Nat.mod_lt _ hp0, ?_⟩
  have hid : (i * d) % p = target := by
    calc (i * d) % p
        = (((target * inv) % p) * d) % p := rfl
      _ = ((target * inv) * d) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (target * (inv * d)) % p := by rw [Nat.mul_assoc]
      _ = (target * (d * inv)) % p := by rw [Nat.mul_comm inv d]
      _ = ((target % p) * ((d * inv) % p)) % p := Nat.mul_mod _ _ _
      _ = ((target % p) * (1 % p)) % p := by rw [hinv.2]
      _ = (target * 1) % p := (Nat.mul_mod target 1 p).symm
      _ = target % p := by rw [Nat.mul_one]
      _ = target := Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)
  calc (a + i * d) % p
      = (a % p + (i * d) % p) % p := Nat.add_mod _ _ _
    _ = (a % p + (r + (p - a % p)) % p) % p := by rw [hid]
    _ = (a % p + (r + (p - a % p))) % p := by
          rw [Nat.add_mod (a % p) ((r + (p - a % p)) % p), Nat.mod_mod (r + (p - a % p)) p,
              ← Nat.add_mod (a % p) (r + (p - a % p))]
    _ = (r + p) % p := by
          have ha : a % p < p := Nat.mod_lt _ hp0
          have : a % p + (r + (p - a % p)) = r + p := by omega
          rw [this]
    _ = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- **Theorem 3.3 (`diagonal_mixed_vdw_prime_exact`):**
    For EVERY prime `p`, `W(p) = p(p - 1) + 1`! -/
theorem diagonal_mixed_vdw_prime_lower {p : Nat} (hp : IsPrime p) :
    ∃ H : List Nat, IsHittingSet p (p * (p - 1)) H ∧ H.length = p - 1 := by
  have hp2 : 2 ≤ p := hp.1
  let H := (List.range (p - 1)).map (fun j => (j + 1) * p)
  refine ⟨H, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    refine ⟨?_, ?_⟩
    · have : 1 * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have : (j + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.mul_comm (p - 1) p] at this; exact this
  · exact nodup_map_inj _ (fun j => (j + 1) * p)
      (fun x y heq => by
        have h := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) heq
        omega)
      (nodup_range (p - 1))
  · intro a d hap
    have hd_lt : d < p := by
      have h1 : (p - 1) * d < (p - 1) * p := by
        have := hap.2.1; have := hap.2.2
        rw [Nat.mul_comm p (p - 1)] at *
        omega
      apply Decidable.byContradiction; intro hge
      have h2 : (p - 1) * p ≤ (p - 1) * d := Nat.mul_le_mul_left (p - 1) (by omega)
      omega
    rcases prime_ap_hits_residue hp hap.1 hd_lt (by omega : 0 < p) with ⟨i, hi, hmod⟩
    refine ⟨i, hi, List.mem_map.mpr ?_⟩
    let q := (a + i * d) / p
    have hdiv : a + i * d = p * q := by
      have := Nat.div_add_mod (a + i * d) p
      rw [hmod, Nat.add_zero] at this; exact this.symm
    have hq_pos : 1 ≤ q := by
      have hpos : 1 ≤ a + i * d := Nat.le_trans hap.2.1 (Nat.le_add_right _ _)
      apply Decidable.byContradiction; intro h0
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
      rw [hq0, Nat.mul_zero] at hdiv; omega
    have hq_le : q ≤ p - 1 := by
      have hle : a + i * d ≤ p * (p - 1) := by
        have : i * d ≤ (p - 1) * d := Nat.mul_le_mul_right d (by omega)
        have := hap.2.2; omega
      rw [hdiv] at hle
      apply Decidable.byContradiction; intro hgt
      have h1 : p * p ≤ p * q := Nat.mul_le_mul_left p (by omega)
      have h2 : p * (p - 1) < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    refine ⟨q - 1, List.mem_range.mpr (by omega), ?_⟩
    have : q - 1 + 1 = q := by omega
    rw [this, Nat.mul_comm, ← hdiv]
  · simp [H]

theorem diagonal_mixed_vdw_prime_exact {p : Nat} (hp : IsPrime p) :
    IsExactMixedVdW p (p * (p - 1) + 1) := by
  refine ⟨diagonal_mixed_vdw_upper_all_k hp.1, ?_⟩
  rcases diagonal_mixed_vdw_prime_lower hp with ⟨H, hHit, hlen⟩
  refine ⟨H, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hHit
  · have := hp.1; omega

/-! ## Section 5: NEW Exact Primality Characterization `W(k) = k(k - 1) + 1 ↔ IsPrime k`! -/

/-- **Discrete Intermediate Value Theorem for `+1`-Step-Upward Integer Functions:**
    If `h : Nat → Int` satisfies `h(j + 1) ≤ h(j) + 1` for all `j < b`, and `h(a) < 0 ≤ h(b)`
    for `a ≤ b`, then there exists `j` with `a < j ≤ b` and `h(j) = 0`! -/
theorem discrete_ivt_zero (h : Nat → Int) :
    ∀ (d a : Nat), (∀ j, a ≤ j → j < a + d → h (j + 1) ≤ h j + 1) →
    h a < 0 → 0 ≤ h (a + d) → ∃ j, a < j ∧ j ≤ a + d ∧ h j = 0 := by
  intro d
  induction d with
  | zero =>
    intro a _ hneg hnonneg
    simp only [Nat.add_zero] at hnonneg
    omega
  | succ d ih =>
    intro a hstep hneg hnonneg
    by_cases hmid : 0 ≤ h (a + d)
    · rcases ih a (fun j h1 h2 => hstep j h1 (by omega)) hneg hmid with ⟨j, hj1, hj2, hj0⟩
      exact ⟨j, hj1, by omega, hj0⟩
    · have hst := hstep (a + d) (by omega) (by omega)
      have hlast : a + d + 1 = a + (d + 1) := by omega
      rw [hlast] at hst
      exact ⟨a + (d + 1), by omega, Nat.le_refl _, by omega⟩

/-- Existence of a first index where a property holds on `[a, b]`. -/
theorem exists_first_nat (P : Nat → Prop) [DecidablePred P] :
    ∀ (n : Nat), (∃ j < n, P j) → ∃ j < n, P j ∧ ∀ i < j, ¬ P i := by
  intro n
  induction n with
  | zero => rintro ⟨j, hj, _⟩; omega
  | succ m ih =>
    intro hex
    by_cases hprev : ∃ j < m, P j
    · rcases ih hprev with ⟨j, hj, hPj, hmin⟩
      exact ⟨j, by omega, hPj, hmin⟩
    · rcases hex with ⟨j, hj, hPj⟩
      have hjm : j = m := by
        apply Decidable.byContradiction; intro hne
        exact hprev ⟨j, by omega, hPj⟩
      rw [hjm] at hPj
      refine ⟨m, by omega, hPj, ?_⟩
      intro i hi hPi
      exact hprev ⟨i, hi, hPi⟩

/-- Existence of a last index where a property holds on `[0, n)`. -/
theorem exists_last_nat (P : Nat → Prop) [DecidablePred P] :
    ∀ (n : Nat), (∃ j < n, P j) → ∃ j < n, P j ∧ ∀ i, j < i → i < n → ¬ P i := by
  intro n
  induction n with
  | zero => rintro ⟨j, hj, _⟩; omega
  | succ m ih =>
    intro hex
    by_cases hm : P m
    · exact ⟨m, by omega, hm, fun i hi1 hi2 => by omega⟩
    · have hprev : ∃ j < m, P j := by
        rcases hex with ⟨j, hj, hPj⟩
        by_cases hjm : j = m
        · subst hjm; exact absurd hPj hm
        · exact ⟨j, by omega, hPj⟩
      rcases ih hprev with ⟨j, hj, hPj, hmax⟩
      refine ⟨j, by omega, hPj, ?_⟩
      intro i hi1 hi2
      by_cases him : i = m
      · subst him; exact hm
      · exact hmax i hi1 (by omega)

/-- **The Monotone-Jump Classification Lemma (`monotone_distinct_mod_classification`):**
    Suppose `m ≥ 3` and `c : Nat → Nat` satisfies:
    (i) `1 ≤ c j ≤ m + 1` for all `j < m`,
    (ii) `c (j + 1) ≤ c j` for all `j + 1 < m`,
    (iii) `j ↦ (j + c j - 1) % m` is injective on `{0, …, m - 1}`.
    Then EITHER `c` is constant on `{0, …, m - 1}`, OR `c` makes a single full drop
    `(m + 1, …, m + 1, 1, …, 1)` at a unique threshold `0 < t < m`! -/
theorem monotone_distinct_mod_classification {m : Nat} (hm : 3 ≤ m) (c : Nat → Nat)
    (hbd : ∀ j < m, 1 ≤ c j ∧ c j ≤ m + 1)
    (hmono : ∀ j, j + 1 < m → c (j + 1) ≤ c j)
    (hinj : ∀ i j, i < m → j < m → (i + c i - 1) % m = (j + c j - 1) % m → i = j) :
    (∀ j < m, c j = c 0) ∨
    (∃ t, 0 < t ∧ t < m ∧ (∀ j < t, c j = m + 1) ∧ (∀ j, t ≤ j → j < m → c j = 1)) := by
  have hmono_le : ∀ i j, i ≤ j → j < m → c j ≤ c i := by
    intro i j hij hjm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hmono (i + d) (by omega)
      exact Nat.le_trans h2 h1
  let u : Nat → Nat := fun j => c 0 - c j
  let h : Nat → Int := fun j => (j : Int) - (u j : Int)
  -- Helper: if `h i = h j` or `h j = h i - m` (i.e. `h i ≡ h j (mod m)`), then `i = j`!
  have hmod_inj : ∀ i j, i < m → j < m → (h i = h j ∨ h i = h j + (m : Int)) → i = j := by
    intro i j hi hj hrel
    apply hinj i j hi hj
    have hci := hbd i hi
    have hcj := hbd j hj
    have hle_i : c i ≤ c 0 := hmono_le 0 i (Nat.zero_le _) hi
    have hle_j : c j ≤ c 0 := hmono_le 0 j (Nat.zero_le _) hj
    have hgi : ((i + c i - 1 : Nat) : Int) = (c 0 - 1 : Int) + h i := by
      dsimp only [h, u]; omega
    have hgj : ((j + c j - 1 : Nat) : Int) = (c 0 - 1 : Int) + h j := by
      dsimp only [h, u]; omega
    rcases hrel with heq | hshift
    · have : i + c i - 1 = j + c j - 1 := by omega
      rw [this]
    · have : i + c i - 1 = (j + c j - 1) + m := by omega
      rw [this, Nat.add_mod_right]
  have hstep : ∀ j, j + 1 < m → h (j + 1) ≤ h j + 1 := by
    intro j hj
    have h1 := hmono j hj
    have hle1 : c j ≤ c 0 := hmono_le 0 j (Nat.zero_le _) (by omega)
    have hle2 : c (j + 1) ≤ c 0 := hmono_le 0 (j + 1) (Nat.zero_le _) hj
    dsimp only [h, u]; omega
  -- Case split on whether `u (m - 1) = 0`!
  by_cases hs0 : u (m - 1) = 0
  · left
    intro j hj
    have h1 := hmono_le 0 j (Nat.zero_le _) hj
    have h2 := hmono_le j (m - 1) (by omega) (by omega)
    dsimp only [u] at hs0
    omega
  · -- Otherwise `u (m - 1) ≥ 1`, so there is a FIRST index `t ∈ [1, m - 1]` with `u t > 0`!
    have hex_pos : ∃ j < m, 0 < u j := ⟨m - 1, by omega, by omega⟩
    rcases exists_first_nat (fun j => 0 < u j) m hex_pos with ⟨t, ht, hut_pos, ht_min⟩
    have ht0 : 0 < t := by
      apply Decidable.byContradiction; intro h0
      have ht_eq : t = 0 := by omega
      subst ht_eq; dsimp only [u] at hut_pos; omega
    have hu_before : ∀ j < t, u j = 0 := by
      intro j hj; have := ht_min j hj; omega
    -- Show `h t < 0` (else `0 ≤ h t < t`, colliding with `h (h t) = h t` since `u (h t) = 0`)!
    have hht_neg : h t < 0 := by
      apply Decidable.byContradiction; intro hnn
      have hval_lt : (h t).toNat < t := by
        dsimp only [h] at hnn ⊢; omega
      have hu_i : u (h t).toNat = 0 := hu_before _ hval_lt
      have heq : h (h t).toNat = h t := by
        dsimp only [h] at hnn hu_i ⊢; omega
      have hcoll := hmod_inj (h t).toNat t (by omega) ht (Or.inl heq)
      omega
    -- Show `u (m - 1) = m` (else `h (m - 1) ≥ 0`, so Discrete IVT gives `h j = 0 = h 0` for `t < j ≤ m - 1`)!
    have hsm : u (m - 1) = m := by
      have hbd0 := hbd 0 (by omega)
      have hbdlast := hbd (m - 1) (by omega)
      have hle_m : u (m - 1) ≤ m := by dsimp only [u]; omega
      apply Decidable.byContradiction; intro hne
      have hlast_nn : 0 ≤ h (m - 1) := by dsimp only [h]; omega
      have hdiff : t + (m - 1 - t) = m - 1 := by omega
      have hstep_t : ∀ j, t ≤ j → j < t + (m - 1 - t) → h (j + 1) ≤ h j + 1 := by
        intro j _ hj; exact hstep j (by omega)
      have hlast_nn' : 0 ≤ h (t + (m - 1 - t)) := by rw [hdiff]; exact hlast_nn
      rcases discrete_ivt_zero h (m - 1 - t) t hstep_t hht_neg hlast_nn' with ⟨j, hj1, hj2, hj0⟩
      have h0 : h 0 = 0 := by dsimp only [h, u]; omega
      have hcoll := hmod_inj 0 j (by omega) (by omega) (Or.inl (h0.trans hj0.symm))
      omega
    -- Hence `c 0 = m + 1` and `c (m - 1) = 1`!
    have hc0 : c 0 = m + 1 := by
      have hbd0 := hbd 0 (by omega); have hbdlast := hbd (m - 1) (by omega)
      dsimp only [u] at hsm; omega
    -- Show `u t = m`! Otherwise there is a LAST index `j2 ∈ [t, m - 2]` with `u j2 < m`!
    have hut_m : u t = m := by
      have hle_m : u t ≤ m := by
        have := hbd t ht; dsimp only [u]; omega
      apply Decidable.byContradiction; intro hlt_m
      have hex_lt : ∃ j < m, t ≤ j ∧ u j < m := ⟨t, ht, Nat.le_refl _, by omega⟩
      rcases exists_last_nat (fun j => t ≤ j ∧ u j < m) m hex_lt with
        ⟨j2, hj2m, ⟨htj2, huj2_lt⟩, hj2_max⟩
      have hj2_lt_last : j2 < m - 1 := by
        apply Decidable.byContradiction; intro hge
        have : j2 = m - 1 := by omega
        subst this; omega
      -- All `j' ∈ (j2, m)` satisfy `u j' = m`!
      have hu_after : ∀ j', j2 < j' → j' < m → u j' = m := by
        intro j' hj'1 hj'2
        have hnot := hj2_max j' hj'1 hj'2
        have hle' : u j' ≤ m := by have := hbd j' hj'2; dsimp only [u]; omega
        omega
      -- Subcase on sign of `h j2`:
      by_cases hhj2_nn : 0 ≤ h j2
      · -- Discrete IVT from `t` to `j2` hits `h j = 0 = h 0`!
        have hdiff : t + (j2 - t) = j2 := by omega
        have hstep_t : ∀ j, t ≤ j → j < t + (j2 - t) → h (j + 1) ≤ h j + 1 := by
          intro j _ hj; exact hstep j (by omega)
        have hnn' : 0 ≤ h (t + (j2 - t)) := by rw [hdiff]; exact hhj2_nn
        rcases discrete_ivt_zero h (j2 - t) t hstep_t hht_neg hnn' with ⟨j, hj1, hj2, hj0⟩
        have h0 : h 0 = 0 := by dsimp only [h, u]; omega
        have hcoll := hmod_inj 0 j (by omega) (by omega) (Or.inl (h0.trans hj0.symm))
        omega
      · -- `h j2 < 0`, so `j' = (h j2 + m).toNat` satisfies `j2 < j' < m` and `h j' = j' - m = h j2`!
        let j' := (h j2 + (m : Int)).toNat
        have hj'_gt : j2 < j' := by
          dsimp only [j', h] at hhj2_nn ⊢; omega
        have hj'_lt : j' < m := by
          dsimp only [j', h] at hhj2_nn ⊢; omega
        have huj' : u j' = m := hu_after j' hj'_gt hj'_lt
        have heq : h j' = h j2 := by
          dsimp only [h, j'] at hhj2_nn huj' ⊢; omega
        have hcoll := hmod_inj j' j2 hj'_lt hj2m (Or.inl heq)
        omega
    -- Finally assemble Case 2: `c j = m + 1` for `j < t`, `c j = 1` for `t ≤ j < m`!
    right
    refine ⟨t, ht0, ht, ?_, ?_⟩
    · intro j hj
      have huj := hu_before j hj
      have hle := hmono_le 0 j (Nat.zero_le _) (by omega)
      dsimp only [u] at huj; omega
    · intro j htj hjm
      have hle := hmono_le t j htj hjm
      have hbdj := hbd j hjm
      dsimp only [u] at hut_m; omega

/-- Choice-free Boolean primality test equivalent to `IsPrime k`. -/
def isPrimeBool (k : Nat) : Bool :=
  decide (2 ≤ k) && (List.range k).all (fun d => decide (d < 2 ∨ k % d ≠ 0))

theorem isPrimeBool_iff (k : Nat) : isPrimeBool k = true ↔ IsPrime k := by
  unfold isPrimeBool IsPrime
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hk2, hall⟩
    refine ⟨hk2, fun d hdvd => ?_⟩
    have hd_pos : 0 < d := by
      cases d with
      | zero => rcases hdvd with ⟨q, hq⟩; simp at hq; omega
      | succ _ => exact Nat.succ_pos _
    have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hdvd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hdk : d = k
      · exact Or.inr hdk
      · exfalso
        have h := of_decide_eq_true (hall d (List.mem_range.mpr (by omega)))
        have hmod : k % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        omega
  · rintro ⟨hk2, hprim⟩
    refine ⟨hk2, fun d hd => ?_⟩
    have hdlt : d < k := List.mem_range.mp hd
    apply decide_eq_true
    by_cases hlt2 : d < 2
    · exact Or.inl hlt2
    · right
      intro hmod
      have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
      rcases hprim d hdvd with h1 | hdk <;> omega

instance instDecidableIsPrime (k : Nat) : Decidable (IsPrime k) :=
  if h : isPrimeBool k = true then isTrue ((isPrimeBool_iff k).mp h)
  else isFalse (fun hp => h ((isPrimeBool_iff k).mpr hp))

/-- Every composite `k ≥ 4` has a proper divisor `2 ≤ d < k` (choice-free via `List.find?`!). -/
theorem exists_proper_divisor_of_composite {k : Nat} (hk : 4 ≤ k) (hcomp : ¬ IsPrime k) :
    ∃ d, 2 ≤ d ∧ d < k ∧ d ∣ k := by
  cases hfind : (List.range k).find? (fun d => decide (2 ≤ d ∧ k % d = 0)) with
  | some d =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred0 := List.find?_some hfind
    have hpred : 2 ≤ d ∧ k % d = 0 := of_decide_eq_true (by simpa using hpred0)
    exact ⟨d, hpred.1, List.mem_range.mp hmem, Nat.dvd_of_mod_eq_zero hpred.2⟩
  | none =>
    exfalso
    apply hcomp
    rw [← isPrimeBool_iff]
    unfold isPrimeBool
    rw [Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by omega, fun d hd => ?_⟩
    have hnot := List.find?_eq_none.mp hfind d hd
    apply decide_eq_true
    by_cases hlt2 : d < 2
    · exact Or.inl hlt2
    · right
      intro hmod
      have : decide (2 ≤ d ∧ k % d = 0) = true := decide_eq_true ⟨by omega, hmod⟩
      exact hnot this

/-- Every composite `k ≥ 5` (i.e. composite `k ≥ 4` with `k ≠ 4`) has a proper divisor `3 ≤ d < k`! -/
theorem exists_proper_divisor_ge3_of_composite {k : Nat} (hk : 5 ≤ k) (hcomp : ¬ IsPrime k) :
    ∃ d, 3 ≤ d ∧ d < k ∧ d ∣ k := by
  rcases exists_proper_divisor_of_composite (by omega) hcomp with ⟨d, hd2, hdk, hdvd⟩
  by_cases hd3 : 3 ≤ d
  · exact ⟨d, hd3, hdk, hdvd⟩
  · have hd_eq : d = 2 := by omega
    subst hd_eq
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, by omega, by omega, ⟨2, by rw [Nat.mul_comm]; exact hq⟩⟩

/-- **Theorem 3.4A (`diagonal_mixed_vdw_composite_upper` — NEW):**
    For EVERY composite integer `k ≥ 4`, `W(k) ≤ k(k - 1)` (strictly below the prime ceiling
    `k(k - 1) + 1`!). -/
theorem diagonal_mixed_vdw_composite_upper {k : Nat} (hk : 4 ≤ k) (hcomp : ¬ IsPrime k) :
    MixedVdWHolds k (k * (k - 1)) := by
  intro H hHit
  apply Decidable.byContradiction; intro hlt
  have hle : H.length ≤ k - 1 := by omega
  let m := k - 1
  have hm3 : 3 ≤ m := by omega
  -- Step A: Bucket elements of `H` by step-1 block `b(x) = (x - 1) / k ∈ {0, …, m - 1}`.
  let blk : Nat → Nat := fun x => (x - 1) / k
  have hblk_bd : ∀ x ∈ H, blk x < m := by
    intro x hx
    have hbd := hHit.1 x hx
    dsimp only [blk]
    have hmul : k * (k - 1) = m * k := by rw [Nat.mul_comm]
    have hxlt : x - 1 < m * k := by omega
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hxlt
  have hblk_surj : ∀ j < m, ∃ x ∈ H, blk x = j := by
    intro j hj
    have hB : IsKApIn k (k * (k - 1)) (j * k + 1) 1 := by
      refine ⟨by omega, by omega, ?_⟩
      have h1 : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
      have h2 : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
      have h3 : m * k = k * (k - 1) := Nat.mul_comm _ _
      omega
    rcases hHit.2.2 (j * k + 1) 1 hB with ⟨i, hi, hmem⟩
    refine ⟨j * k + 1 + i * 1, hmem, ?_⟩
    dsimp only [blk]
    have hsub : j * k + 1 + i * 1 - 1 = i + j * k := by omega
    rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hi, Nat.zero_add]
  have huniq := unique_bucket_of_surj_and_le H blk m hHit.2.1 hblk_bd hblk_surj hle
  -- Extract the unique element `elem j ∈ H` in block `j` via decidable `List.find?`!
  let elem : Nat → Nat := fun j =>
    match H.find? (fun x => decide (blk x = j)) with
    | some x => x
    | none => 0
  have helem_spec : ∀ j < m, elem j ∈ H ∧ blk (elem j) = j := by
    intro j hj
    dsimp only [elem]
    cases hfind : H.find? (fun x => decide (blk x = j)) with
    | none =>
      rcases hblk_surj j hj with ⟨x, hx, hbx⟩
      have hnone := List.find?_eq_none.mp hfind x hx
      simp [hbx] at hnone
    | some x =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      exact ⟨hmem, of_decide_eq_true hpred⟩
  have hmem_elem : ∀ x ∈ H, x = elem (blk x) := by
    intro x hx
    have hbx := hblk_bd x hx
    have hsp := helem_spec (blk x) hbx
    exact huniq x hx (elem (blk x)) hsp.1 hsp.2.symm
  -- Define `c j = elem j - j * k ∈ [1, k]` so `elem j = j * k + c j`.
  let c : Nat → Nat := fun j => elem j - j * k
  have helem_eq : ∀ j < m, elem j = j * k + c j ∧ 1 ≤ c j ∧ c j ≤ k := by
    intro j hj
    have hsp := helem_spec j hj
    have hbdx := hHit.1 (elem j) hsp.1
    have hdiv : (elem j - 1) / k = j := hsp.2
    have hrem : (elem j - 1) % k < k := Nat.mod_lt _ (by omega)
    have hdm : k * ((elem j - 1) / k) + (elem j - 1) % k = elem j - 1 := Nat.div_add_mod _ _
    rw [hdiv, Nat.mul_comm] at hdm
    dsimp only [c]
    omega
  -- Step B: Monotonicity `c (j + 1) ≤ c j` for all `j + 1 < m`!
  have hmono : ∀ j, j + 1 < m → c (j + 1) ≤ c j := by
    intro j hj
    have hej := helem_eq j (by omega)
    have hej1 := helem_eq (j + 1) hj
    -- Consider the step-1 `k`-AP starting at `elem j + 1`:
    have hAp : IsKApIn k (k * (k - 1)) (elem j + 1) 1 := by
      refine ⟨by omega, by omega, ?_⟩
      have h1 : (j + 2) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
      have h2 : (j + 2) * k = j * k + 2 * k := by rw [Nat.add_mul]
      have h3 : m * k = k * (k - 1) := Nat.mul_comm _ _
      omega
    rcases hHit.2.2 (elem j + 1) 1 hAp with ⟨i, hi, hmem⟩
    let x := elem j + 1 + i * 1
    have hbx_eq : blk x = j + 1 := by
      -- Since `x > elem j` and `x ∈ B_j ∪ B_{j+1}` and `x ∈ H`, `blk x` cannot be `j`!
      have hx_le : x ≤ (j + 1) * k + c j := by
        have : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
        dsimp only [x]; omega
      have hge_j : j ≤ blk x := by
        dsimp only [blk, x]
        have : j * k ≤ elem j + 1 + i * 1 - 1 := by omega
        have h1 := Nat.div_le_div_right (c := k) this
        rw [Nat.mul_div_cancel _ (by omega : 0 < k)] at h1
        exact h1
      have hle_j1 : blk x ≤ j + 1 := by
        dsimp only [blk]
        have h1 : (j + 1) * k + c j - 1 < (j + 2) * k := by
          have : (j + 2) * k = (j + 1) * k + k := by
            have h2 : j + 2 = (j + 1) + 1 := rfl
            rw [h2, Nat.add_mul, Nat.one_mul]
          omega
        have h2 : x - 1 < (j + 2) * k := by omega
        have h3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr h2
        omega
      by_cases hbj : blk x = j
      · have heqx : x = elem j := by
          have := hmem_elem x hmem
          rw [hbj] at this; exact this
        dsimp only [x] at heqx; omega
      · omega
    have hx_eq : x = elem (j + 1) := by
      have := hmem_elem x hmem
      rw [hbx_eq] at this; exact this
    have : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
    dsimp only [x] at hx_eq
    omega
  -- Step C: Step-`m` (`m = k - 1`) APs force `j ↦ (j + c j - 1) % m` to be surjective hence injective on `[0, m)`!
  have hres_surj : ∀ r < m, ∃ j < m, (j + c j - 1) % m = r := by
    intro r hr
    have hQ : IsKApIn k (k * (k - 1)) (r + 1) m := by
      refine ⟨by omega, by omega, ?_⟩
      have h1 : m + m * m = k * m := by
        have : k = m + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have : r + 1 + (k - 1) * m ≤ m + m * m := by
        change r + 1 + m * m ≤ m + m * m; omega
      change r + 1 + (k - 1) * m ≤ k * m; omega
    rcases hHit.2.2 (r + 1) m hQ with ⟨i, hi, hmem⟩
    let x := r + 1 + i * m
    let j := blk x
    have hjm : j < m := hblk_bd x hmem
    have hxj : x = elem j := hmem_elem x hmem
    have hej := helem_eq j hjm
    refine ⟨j, hjm, ?_⟩
    -- Notice `x - 1 = r + i * m` and `x - 1 = j * k + c j - 1 = j * m + (j + c j - 1)`!
    have hxm : (x - 1) % m = r := by
      have hsub : x - 1 = r + i * m := by dsimp only [x]; omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hjm_eq : (x - 1) % m = (j + c j - 1) % m := by
      have hsub : x - 1 = (j + c j - 1) + j * m := by
        have hk_eq : j * k = j * m + j := by
          have : k = m + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
        omega
      rw [hsub, Nat.add_mul_mod_self_right]
    rw [← hjm_eq, hxm]
  have hres_inj : ∀ i j, i < m → j < m → (i + c i - 1) % m = (j + c j - 1) % m → i = j := by
    have hsurj_list : ∀ r < m, ∃ j ∈ List.range m, (j + c j - 1) % m = r := by
      intro r hr
      rcases hres_surj r hr with ⟨j, hjm, hEq⟩
      exact ⟨j, List.mem_range.mpr hjm, hEq⟩
    have hu := unique_bucket_of_surj_and_le (List.range m) (fun j => (j + c j - 1) % m) m
      (nodup_range m) (fun j _ => Nat.mod_lt _ (by omega)) hsurj_list
      (by rw [List.length_range]; exact Nat.le_refl _)
    intro i j hi hj hEq
    exact hu i (List.mem_range.mpr hi) j (List.mem_range.mpr hj) hEq
  -- Step D: Apply the Monotone-Jump Classification Lemma!
  have hbd_c : ∀ j < m, 1 ≤ c j ∧ c j ≤ m + 1 := by
    intro j hj
    have hej := helem_eq j hj
    exact ⟨hej.2.1, by omega⟩
  rcases monotone_distinct_mod_classification hm3 c hbd_c hmono hres_inj with hconst | ⟨t, ht0, htm, hhi, hlo⟩
  · -- Subcase E1: Constant `c j = c 0` for all `j < m`!
    rcases exists_proper_divisor_of_composite hk hcomp with ⟨d, hd2, hdk, ⟨q, hkq⟩⟩
    let r := if c 0 % d = 1 then 2 else 1
    have hr1 : 1 ≤ r := by dsimp only [r]; split <;> omega
    have hrd : r ≤ d := by dsimp only [r]; split <;> omega
    have hr_ne : r % d ≠ c 0 % d := by
      dsimp only [r]
      by_cases h1 : c 0 % d = 1
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn), h1]
        by_cases hd_eq2 : d = 2
        · subst hd_eq2; decide
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h1)]
        rw [Nat.mod_eq_of_lt (by omega)]; exact Ne.symm h1
    have hAp : IsKApIn k (k * (k - 1)) r d := by
      refine ⟨by omega, hr1, ?_⟩
      have h1 : d + (k - 1) * d = k * d := by
        have : (k - 1) * d + 1 * d = k * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      have h2 : k * d ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
      omega
    rcases hHit.2.2 r d hAp with ⟨i, hi, hmem⟩
    let j := blk (r + i * d)
    have hjm : j < m := hblk_bd _ hmem
    have heq : r + i * d = elem j := hmem_elem _ hmem
    have hej := helem_eq j hjm
    have hcj : c j = c 0 := hconst j hjm
    have hmod_lhs : (r + i * d) % d = r % d := Nat.add_mul_mod_self_right r i d
    have hmod_rhs : (elem j) % d = c 0 % d := by
      rw [hej.1, hcj, hkq]
      have : j * (d * q) + c 0 = c 0 + (j * q) * d := by
        rw [Nat.add_comm]; congr 1
        rw [Nat.mul_comm d q, Nat.mul_assoc]
      rw [this, Nat.add_mul_mod_self_right]
    rw [heq, hmod_rhs] at hmod_lhs
    exact hr_ne hmod_lhs.symm
  · -- Subcase E2: Single full drop `c j = k` (`j < t`), `c j = 1` (`t ≤ j < m`)!
    by_cases hk4 : k = 4
    · -- Explicit `k = 4`: `m = 3`, `t ∈ {1, 2}`!
      have ht_cases : t = 1 ∨ t = 2 := by omega
      rcases ht_cases with ht1 | ht2
      · -- `t = 1`: `H` misses `{6, 8, 10, 12}`!
        have hAp : IsKApIn k (k * (k - 1)) 6 2 := by
          subst hk4; refine ⟨by omega, by omega, by omega⟩
        rcases hHit.2.2 6 2 hAp with ⟨i, hi, hmem⟩
        let x := 6 + i * 2
        let j := blk x
        have hjm : j < m := hblk_bd x hmem
        have hxj : x = elem j := hmem_elem x hmem
        have hej := helem_eq j hjm
        have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj_cases with hj0 | hj1 | hj2
        · rw [hj0] at hxj hej; have hc0 := hhi 0 (by omega); dsimp only [x] at hxj; omega
        · rw [hj1] at hxj hej; have hc1 := hlo 1 (by omega) (by omega); dsimp only [x] at hxj; omega
        · rw [hj2] at hxj hej; have hc2 := hlo 2 (by omega) (by omega); dsimp only [x] at hxj; omega
      · -- `t = 2`: `H` misses `{1, 3, 5, 7}`!
        have hAp : IsKApIn k (k * (k - 1)) 1 2 := by
          subst hk4; refine ⟨by omega, by omega, by omega⟩
        rcases hHit.2.2 1 2 hAp with ⟨i, hi, hmem⟩
        let x := 1 + i * 2
        let j := blk x
        have hjm : j < m := hblk_bd x hmem
        have hxj : x = elem j := hmem_elem x hmem
        have hej := helem_eq j hjm
        have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj_cases with hj0 | hj1 | hj2
        · rw [hj0] at hxj hej; have hc0 := hhi 0 (by omega); dsimp only [x] at hxj; omega
        · rw [hj1] at hxj hej; have hc1 := hhi 1 (by omega); dsimp only [x] at hxj; omega
        · rw [hj2] at hxj hej; have hc2 := hlo 2 (by omega) (by omega); dsimp only [x] at hxj; omega
    · -- `k ≥ 5` composite: pick proper divisor `3 ≤ d < k` and step-`d` `k`-AP `{2 + i*d}`!
      rcases exists_proper_divisor_ge3_of_composite (by omega) hcomp with ⟨d, hd3, hdk, ⟨q, hkq⟩⟩
      have hAp : IsKApIn k (k * (k - 1)) 2 d := by
        refine ⟨by omega, by omega, ?_⟩
        have h1 : d + (k - 1) * d = k * d := by
          have : (k - 1) * d + 1 * d = k * d := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        have h2 : k * d ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
        omega
      rcases hHit.2.2 2 d hAp with ⟨i, hi, hmem⟩
      let j := blk (2 + i * d)
      have hjm : j < m := hblk_bd _ hmem
      have heq : 2 + i * d = elem j := hmem_elem _ hmem
      have hej := helem_eq j hjm
      have hmod_lhs : (2 + i * d) % d = 2 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hjt : j < t
      · have hcj : c j = k := by have := hhi j hjt; omega
        have hmod_rhs : (elem j) % d = 0 := by
          rw [hej.1, hcj, hkq]
          have : j * (d * q) + d * q = ((j + 1) * q) * d := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm d q, Nat.mul_assoc]
          rw [this, Nat.mul_mod_left]
        rw [heq, hmod_rhs] at hmod_lhs; omega
      · have hcj : c j = 1 := hlo j (by omega) hjm
        have hmod_rhs : (elem j) % d = 1 := by
          rw [hej.1, hcj, hkq]
          have : j * (d * q) + 1 = 1 + (j * q) * d := by
            rw [Nat.add_comm]; congr 1
            rw [Nat.mul_comm d q, Nat.mul_assoc]
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [heq, hmod_rhs] at hmod_lhs; omega

/-- **Theorem 3.4B (`diagonal_mixed_vdw_ceiling_iff_prime` — NEW):**
    For EVERY `k ≥ 2`, the quadratic ceiling `W(k) = k(k - 1) + 1` is attained
    IF AND ONLY IF `k` is prime! -/
theorem diagonal_mixed_vdw_ceiling_iff_prime {k : Nat} (hk : 2 ≤ k) :
    IsExactMixedVdW k (k * (k - 1) + 1) ↔ IsPrime k := by
  constructor
  · intro hex
    apply Decidable.byContradiction; intro hcomp
    have hk4 : 4 ≤ k := by
      have hnot2 : k ≠ 2 := fun h2 => hcomp (h2 ▸ (by decide : IsPrime 2))
      have hnot3 : k ≠ 3 := fun h3 => hcomp (h3 ▸ (by decide : IsPrime 3))
      omega
    have hupper := diagonal_mixed_vdw_composite_upper hk4 hcomp
    rcases hex.2 with ⟨H, hHit, hlt⟩
    rw [Nat.add_sub_cancel] at hHit
    have hge := hupper H hHit
    omega
  · exact diagonal_mixed_vdw_prime_exact

/-! ## Section 6: NEW Universal Shift-2 Composite Lower Bound `W(k) ≥ (k - 1)p + 3` -/

/-- **Theorem 3.5 (`diagonal_mixed_vdw_shift_lower_all_k` — NEW):**
    For EVERY prime `p` and EVERY `k ≥ p + 1`, there exists a `(k - 1)`-element hitting set
    `H = [p + 1] ∪ {j*p + 2 : 1 ≤ j ≤ k - 2}` of `[1, (k - 1)p + 2]`, proving
    `W(k) ≥ (k - 1)p + 3` (strictly beating `(k - 1)p + 1` by `+2` for every composite `k`)! -/
theorem diagonal_mixed_vdw_shift_lower_all_k {p k : Nat} (hp : IsPrime p) (hk : p + 1 ≤ k) :
    ∃ H : List Nat, IsHittingSet k ((k - 1) * p + 2) H ∧ H.length = k - 1 := by
  have hp2 : 2 ≤ p := hp.1
  let Htail := (List.range (k - 2)).map (fun j => (j + 1) * p + 2)
  let H := (p + 1) :: Htail
  refine ⟨H, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Range `[1, (k-1)*p + 2]`
    intro x hx
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      have : 2 * p ≤ (k - 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    | inr ht =>
      rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have h1 : (j + 1) * p ≤ (k - 2) * p := Nat.mul_le_mul_right p (by omega)
      have h2 : (k - 2) * p ≤ (k - 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
  · -- `Nodup`
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_inj _ (fun j => (j + 1) * p + 2)
      (fun x y heq => by
        have h1 : (x + 1) * p = (y + 1) * p := by omega
        have h2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h1
        omega)
      (nodup_range (k - 2))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨j, _, heq⟩
    -- `(j + 1) * p + 2 = p + 1` impossible since `j ≥ 0 ⇒ (j+1)*p + 2 ≥ p + 2 > p + 1`!
    have : 1 * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  · -- Every `k`-AP `(a, d)` in `[1, (k - 1)p + 2]` hits `H`!
    intro a d hap
    have hd_le_p : d ≤ p := by
      have h1 : (k - 1) * d ≤ (k - 1) * p + 1 := by
        have := hap.2.1; have := hap.2.2; omega
      apply Decidable.byContradiction; intro hgt
      have h2 : (k - 1) * (p + 1) ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    by_cases hdp : d = p
    · -- Case 1: `d = p` forces `a ∈ {1, 2}`!
      subst hdp
      have ha_le2 : a ≤ 2 := by have := hap.2.2; omega
      have ha_cases : a = 1 ∨ a = 2 := by have := hap.2.1; omega
      rcases ha_cases with rfl | rfl
      · refine ⟨1, by omega, ?_⟩
        rw [Nat.one_mul, Nat.add_comm]
        exact List.mem_cons_self ..
      · refine ⟨1, by omega, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩)⟩
        omega
    · -- Case 2: `1 ≤ d < p`! Hit target residue `2 % p` within the first `p` terms!
      have hd1_ge : 1 ≤ d := hap.1
      have hd_lt : d < p := by omega
      rcases prime_ap_hits_residue (a := a) hp hd1_ge hd_lt (Nat.mod_lt 2 (by omega)) with ⟨i0, hi0, hmod⟩
      let x := a + i0 * d
      have hx_lt_end : x < (k - 1) * p + 2 := by
        have h1 : i0 * d < (k - 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have := hap.2.2; dsimp only [x]; omega
      by_cases hx2 : x = 2
      · -- Subcase `a + i0 * d = 2`:
        by_cases hi0_zero : i0 = 0
        · -- `a = 2`: take `i = p < k`, hitting `2 + p * d = d * p + 2 ∈ Htail`!
          have ha2 : a = 2 := by dsimp only [x] at hx2; rw [hi0_zero, Nat.zero_mul, Nat.add_zero] at hx2; exact hx2
          refine ⟨p, by omega, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩)⟩
          have hd1 : d - 1 + 1 = d := by omega
          rw [hd1, ha2, Nat.mul_comm p d, Nat.add_comm]
        · -- `i0 ≥ 1` and `a + i0 * d = 2` forces `a = 1, d = 1`! Take `i = p < k`, hitting `p + 1 ∈ H`!
          have h1d : 1 * 1 ≤ i0 * d := Nat.mul_le_mul (by omega) hd1_ge
          have ha_eq : a = 1 := by have := hap.2.1; dsimp only [x] at hx2; omega
          have hi0d : i0 * d = 1 := by dsimp only [x] at hx2; omega
          have hd_eq : d = 1 := by
            apply Decidable.byContradiction; intro hdne
            have : 1 * 2 ≤ i0 * d := Nat.mul_le_mul (by omega) (by omega)
            omega
          refine ⟨p, by omega, ?_⟩
          rw [ha_eq, hd_eq, Nat.mul_one, Nat.add_comm]
          exact List.mem_cons_self ..
      · -- `x ≠ 2` and `x % p = 2 % p`:
        -- First note `x ≥ 3` (cannot be `1` since `1 % p ≠ 2 % p` for all `p ≥ 2`!).
        have hx_ge3 : 3 ≤ x := by
          have hx1 : 1 ≤ x := Nat.le_trans hap.2.1 (Nat.le_add_right _ _)
          apply Decidable.byContradiction; intro hlt3
          have hx_eq1 : x = 1 := by omega
          dsimp only [x] at hx_eq1
          rw [hx_eq1] at hmod
          by_cases hp_eq2 : p = 2
          · subst hp_eq2; simp at hmod
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
        -- Hence `x - 2 ≥ 1` and `(x - 2) % p = 0`!
        have hdiv_sub : (x - 2) % p = 0 := by
          have hx_eq : x = (x - 2) + 2 := by omega
          have hm1 : ((x - 2) + 2) % p = 2 % p := by rw [← hx_eq]; exact hmod
          have hdm := Nat.div_add_mod (x - 2) p
          let r := (x - 2) % p
          have hr_lt : r < p := Nat.mod_lt _ (by omega)
          have h2 : (r + 2 % p) % p = 2 % p := by
            calc (r + 2 % p) % p
                = ((x - 2) % p + 2 % p) % p := rfl
              _ = ((x - 2) + 2) % p := (Nat.add_mod _ _ _).symm
              _ = 2 % p := hm1
          have h2lt : 2 % p < p := Nat.mod_lt 2 (by omega)
          by_cases hsum : r + 2 % p < p
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · have hsub : (r + 2 % p) % p = r + 2 % p - p := by
              have h1 : r + 2 % p = (r + 2 % p - p) + p := by omega
              conv => lhs; rw [h1]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h2; omega
        let q := (x - 2) / p
        have hmul_eq : x - 2 = p * q := by
          have := Nat.div_add_mod (x - 2) p
          rw [hdiv_sub, Nat.add_zero] at this; exact this.symm
        have hq_pos : 1 ≤ q := by
          apply Decidable.byContradiction; intro h0
          have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
          rw [hq0, Nat.mul_zero] at hmul_eq; omega
        have hq_le : q ≤ k - 2 := by
          apply Decidable.byContradiction; intro hgt
          have h1 : p * (k - 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_comm p (k - 1)] at h1
          omega
        refine ⟨i0, by omega, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q - 1, List.mem_range.mpr (by omega), ?_⟩)⟩
        have hq1 : q - 1 + 1 = q := by omega
        rw [hq1, Nat.mul_comm q p, ← hmul_eq]
        dsimp only [x]; omega
  · simp [H, Htail]; omega

/-! ## Section 7: Exact Small Values `W(2..6)` & Composite-Gap Jump Disproof at `k = 10` -/

theorem isPrime_2 : IsPrime 2 := by decide
theorem isPrime_3 : IsPrime 3 := by decide
theorem isPrime_5 : IsPrime 5 := by decide
theorem isPrime_7 : IsPrime 7 := by decide
theorem not_isPrime_4 : ¬ IsPrime 4 := by decide

/-- Exact `W(2) = 3`, `W(3) = 7`, `W(5) = 21` directly from `diagonal_mixed_vdw_prime_exact`! -/
theorem exact_W2_eq_3 : IsExactMixedVdW 2 3 := diagonal_mixed_vdw_prime_exact isPrime_2
theorem exact_W3_eq_7 : IsExactMixedVdW 3 7 := diagonal_mixed_vdw_prime_exact isPrime_3
theorem exact_W5_eq_21 : IsExactMixedVdW 5 21 := diagonal_mixed_vdw_prime_exact isPrime_5

/-- **Exact `W(4) = 12` (`exact_W4_eq_12`)** proved WITHOUT ANY SEARCH by intersecting our
    universal composite upper bound (`W(4) ≤ 12`) with our universal shift-2 lower bound (`W(4) ≥ 12`)! -/
theorem exact_W4_eq_12 : IsExactMixedVdW 4 12 := by
  refine ⟨diagonal_mixed_vdw_composite_upper (Nat.le_refl 4) not_isPrime_4, ?_⟩
  rcases diagonal_mixed_vdw_shift_lower_all_k (p := 3) (k := 4) isPrime_3 (Nat.le_refl 4) with ⟨H, hHit, hlen⟩
  exact ⟨H, hHit, by omega⟩

/-- Decidable finite verifier checking that a list `H` hits EVERY `k`-AP in `[1, n]`. -/
def checkHitsAllKAp (k n : Nat) (H : List Nat) : Bool :=
  (List.range n).all fun d0 =>
    let d := d0 + 1
    (List.range n).all fun a0 =>
      let a := a0 + 1
      if a + (k - 1) * d ≤ n then
        (List.range k).any fun i => H.contains (a + i * d)
      else true

theorem isHittingSet_of_check {k n : Nat} {H : List Nat} (hk : 2 ≤ k)
    (hbd : H.all (fun x => decide (1 ≤ x ∧ x ≤ n)) = true)
    (hnd : H.Nodup)
    (hchk : checkHitsAllKAp k n H = true) : IsHittingSet k n H := by
  refine ⟨?_, hnd, ?_⟩
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hbd x hx)
  · intro a d hap
    have hd_lt : d - 1 < n := by
      have h1 : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      have := hap.2.1; have := hap.2.2; omega
    have ha_lt : a - 1 < n := by have := hap.2.1; have := hap.2.2; omega
    have h1 := List.all_eq_true.mp hchk (d - 1) (List.mem_range.mpr hd_lt)
    have h2 := List.all_eq_true.mp h1 (a - 1) (List.mem_range.mpr ha_lt)
    have hd1 : d - 1 + 1 = d := by have := hap.1; omega
    have ha1 : a - 1 + 1 = a := by have := hap.2.1; omega
    dsimp only at h2
    rw [hd1, ha1, ite_eq_left_iff.mpr (fun hn => absurd hap.2.2 hn)] at h2
    rcases List.any_eq_true.mp h2 with ⟨i, hi, hc⟩
    exact ⟨i, List.mem_range.mp hi, List.contains_iff_mem.mp hc⟩

/-- Pure-kernel witness `H₁₀ = [10, 19, 24, 29, 38, 46, 47, 51, 60]` hitting EVERY 10-AP in `[1, 68]`! -/
def witnessH10 : List Nat := [10, 19, 24, 29, 38, 46, 47, 51, 60]

/-- **Theorem 3.6 (`diagonal_mixed_vdw_composite_jump_k10` — NEW):**
    At `k = 10` (the first composite with prime gap `10 - 7 = 3`), the shift-2 formula
    `(10 - 1) · 7 + 3 = 66` STRICTLY FAILS: `witnessH10` (`|H₁₀| = 9 < 10`) hits every 10-AP
    in `[1, 68]`, proving `W(10) ≥ 69 > 66` (zero `native_decide`, pure kernel `decide`)! -/
theorem diagonal_mixed_vdw_composite_jump_k10 :
    IsHittingSet 10 68 witnessH10 ∧ witnessH10.length = 9 ∧ ¬ MixedVdWHolds 10 68 := by
  have hHit : IsHittingSet 10 68 witnessH10 :=
    isHittingSet_of_check (k := 10) (n := 68) (H := witnessH10) (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨hHit, rfl, ?_⟩
  intro hW
  have hge := hW witnessH10 hHit
  have hlen : witnessH10.length = 9 := rfl
  omega

/-- Pure-kernel certification of `W(6) = 28` (`exact_W6_eq_28`)!
    Lower bound `W(6) ≥ 28` comes directly from `diagonal_mixed_vdw_shift_lower_all_k` at `(p=5, k=6)`.
    Upper bound `W(6) ≤ 28`: every 5-element strictly increasing step-1 hitting chain in `[1, 28]`
    (all 756 of them) misses an explicit 6-AP with `d ∈ {2, 3, 4, 5}`, verified purely in the Lean kernel! -/
def missesNonUnit6Ap28 (h1 h2 h3 h4 h5 : Nat) : Bool :=
  let H := [h1, h2, h3, h4, h5]
  [2, 3, 4, 5].any fun d =>
    (List.range 28).any fun a0 =>
      let a := a0 + 1
      decide (a + 5 * d ≤ 28) &&
      (List.range 6).all fun i => !H.contains (a + i * d)

def checkAllChains28 : Bool :=
  (List.range 6).all fun i1 =>
    let h1 := i1 + 1
    (List.range 6).all fun i2 =>
      let h2 := h1 + 1 + i2
      (List.range 6).all fun i3 =>
        let h3 := h2 + 1 + i3
        (List.range 6).all fun i4 =>
          let h4 := h3 + 1 + i4
          (List.range 6).all fun i5 =>
            let h5 := h4 + 1 + i5
            if 23 ≤ h5 ∧ h5 ≤ 28 then missesNonUnit6Ap28 h1 h2 h3 h4 h5 else true

theorem checkAllChains28_true : checkAllChains28 = true := by decide

/-- Helper: any hitting set `H` on `[1, 28]` of size `< 6` can be extended to a 5-element
    duplicate-free subset of `[1, 28]` (which is still a hitting set). -/
theorem extend_to_size_5 {H : List Nat}
    (hbd : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 28) (hnd : H.Nodup) (hle : H.length ≤ 5) :
    ∃ H' : List Nat, (∀ x ∈ H, x ∈ H') ∧ (∀ x ∈ H', 1 ≤ x ∧ x ≤ 28) ∧ H'.Nodup ∧ H'.length = 5 := by
  -- Induction on `5 - H.length` adding the smallest unused integer in `[1, 28]`.
  suffices h : ∀ d : Nat, ∀ L : List Nat,
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ 28) → L.Nodup → L.length + d = 5 →
      ∃ L' : List Nat, (∀ x ∈ L, x ∈ L') ∧ (∀ x ∈ L', 1 ≤ x ∧ x ≤ 28) ∧ L'.Nodup ∧ L'.length = 5 by
    exact h (5 - H.length) H hbd hnd (by omega)
  intro d
  induction d with
  | zero =>
    intro L hbdL hndL hlen
    exact ⟨L, fun _ hx => hx, hbdL, hndL, by omega⟩
  | succ d ih =>
    intro L hbdL hndL hlen
    -- Since `L.length < 5 < 28`, there is an element `y ∈ [1, 28]` not in `L`!
    have hex_unused : ∃ y ∈ (List.range 28).map (· + 1), y ∉ L := by
      cases hfind : ((List.range 28).map (· + 1)).find? (fun y => !L.contains y) with
      | some y =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        have hnot : y ∉ L := by
          intro hy
          have hc := List.contains_iff_mem.mpr hy
          rw [hc] at hpred; simp at hpred
        exact ⟨y, hmem, hnot⟩
      | none =>
        exfalso
        have hsub : ∀ y ∈ (List.range 28).map (· + 1), y ∈ L := by
          intro y hy
          have hnot := List.find?_eq_none.mp hfind y hy
          cases hc : L.contains y
          · rw [hc] at hnot; simp at hnot
          · exact List.contains_iff_mem.mp hc
        have hnd28 : ((List.range 28).map (· + 1)).Nodup :=
          nodup_map_inj _ (· + 1) (fun _ _ h => by omega) (nodup_range 28)
        have hle28 := nodup_subset_length_le _ L hnd28 hsub
        rw [List.length_map, List.length_range] at hle28
        omega
    rcases hex_unused with ⟨y, hy_mem, hy_not⟩
    rcases List.mem_map.mp hy_mem with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hbd' : ∀ x ∈ (j + 1) :: L, 1 ≤ x ∧ x ≤ 28 := by
      intro x hx
      cases List.mem_cons.mp hx with
      | inl h => subst h; omega
      | inr h => exact hbdL x h
    have hnd' : ((j + 1) :: L).Nodup := List.nodup_cons.mpr ⟨hy_not, hndL⟩
    rcases ih ((j + 1) :: L) hbd' hnd' (by simp [List.length_cons]; omega) with
      ⟨L', hsub', hbdL', hndL', hlenL'⟩
    exact ⟨L', fun x hx => hsub' x (List.mem_cons_of_mem _ hx), hbdL', hndL', hlenL'⟩

/-- Insertion sort on `List Nat` preserving membership, length, and `Nodup`. -/
def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t => if x ≤ a then x :: a :: t else a :: insertNat x t

def sortNat : List Nat → List Nat
  | [] => []
  | a :: t => insertNat a (sortNat t)

theorem mem_insertNat (x y : Nat) (l : List Nat) : y ∈ insertNat x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertNat]
  | cons a t ih =>
    unfold insertNat
    by_cases h : x ≤ a
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      simp [List.mem_cons]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ht)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht)
      · rintro (rfl | rfl | ht)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht)

theorem mem_sortNat (y : Nat) (l : List Nat) : y ∈ sortNat l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortNat]
  | cons a t ih =>
    unfold sortNat
    rw [mem_insertNat, ih, List.mem_cons]

theorem length_insertNat (x : Nat) (l : List Nat) : (insertNat x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertNat]
  | cons a t ih =>
    unfold insertNat
    by_cases h : x ≤ a
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; simp
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]; simp [ih]

theorem length_sortNat (l : List Nat) : (sortNat l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => unfold sortNat; rw [length_insertNat, ih, List.length_cons]

def IsStrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ IsStrictlySorted (b :: t)

theorem strictlySorted_insertNat (x : Nat) (l : List Nat)
    (hs : IsStrictlySorted l) (hnot : x ∉ l) : IsStrictlySorted (insertNat x l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    unfold insertNat
    have hxne : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hxnt : x ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
    by_cases h : x ≤ a
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      exact ⟨by omega, hs⟩
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      cases t with
      | nil => exact ⟨by omega, trivial⟩
      | cons b r =>
        have ih' := ih hs.2 hxnt
        unfold insertNat at ih' ⊢
        by_cases h2 : x ≤ b
        · rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn)] at ih' ⊢
          exact ⟨by omega, ih'⟩
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2)] at ih' ⊢
          exact ⟨hs.1, ih'⟩

theorem strictlySorted_sortNat (l : List Nat) (hnd : l.Nodup) : IsStrictlySorted (sortNat l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    unfold sortNat
    apply strictlySorted_insertNat a (sortNat t) (ih hnd.2)
    intro hm
    exact hnd.1 ((mem_sortNat a t).mp hm)

/-- **Theorem 3.7 (`exact_W6_eq_28` — Pure-Kernel Exact `W(6) = 28`):**
    Combines `diagonal_mixed_vdw_shift_lower_all_k` at `(p=5, k=6)` (`W(6) ≥ 28`) with a
    pure-kernel verification (`checkAllChains28_true`, 0 `native_decide`) ruling out all 756
    step-1 5-element hitting chains on `[1, 28]`! -/
theorem exact_W6_eq_28 : IsExactMixedVdW 6 28 := by
  refine ⟨?_, ?_⟩
  · intro H hHit
    apply Decidable.byContradiction; intro hlt
    have hle : H.length ≤ 5 := by omega
    rcases extend_to_size_5 hHit.1 hHit.2.1 hle with ⟨H', hsub, hbd', hnd', hlen'⟩
    let S := sortNat H'
    have hSlen : S.length = 5 := by rw [length_sortNat, hlen']
    have hSsorted : IsStrictlySorted S := strictlySorted_sortNat H' hnd'
    have hSmem : ∀ x, x ∈ S ↔ x ∈ H' := fun x => mem_sortNat x H'
    have hSHit : ∀ a d, IsKApIn 6 28 a d → ApHits S 6 a d := by
      intro a d hap
      rcases hHit.2.2 a d hap with ⟨i, hi, hmem⟩
      exact ⟨i, hi, (hSmem _).mpr (hsub _ hmem)⟩
    have hSbd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 28 := fun x hx => hbd' x ((hSmem x).mp hx)
    -- Destructure `S = [h1, h2, h3, h4, h5]`!
    rcases S with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | _⟩⟩⟩⟩⟩ <;> simp at hSlen
    have hord : h1 < h2 ∧ h2 < h3 ∧ h3 < h4 ∧ h4 < h5 :=
      ⟨hSsorted.1, hSsorted.2.1, hSsorted.2.2.1, hSsorted.2.2.2.1⟩
    have hb1 : 1 ≤ h1 ∧ h1 ≤ 28 := hSbd h1 (by simp)
    have hb5 : 1 ≤ h5 ∧ h5 ≤ 28 := hSbd h5 (by simp)
    -- Helper: any step-1 6-AP `[a .. a+5]` in `[1, 28]` contains one of `h1..h5`!
    have hhit_interval : ∀ a, 1 ≤ a → a + 5 ≤ 28 →
        (a ≤ h1 ∧ h1 ≤ a + 5) ∨ (a ≤ h2 ∧ h2 ≤ a + 5) ∨ (a ≤ h3 ∧ h3 ≤ a + 5) ∨
        (a ≤ h4 ∧ h4 ≤ a + 5) ∨ (a ≤ h5 ∧ h5 ≤ a + 5) := by
      intro a ha1 ha2
      rcases hSHit a 1 ⟨by omega, ha1, by omega⟩ with ⟨i, hi, hm⟩
      simp only [Nat.mul_one, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
    have hh1_le : h1 ≤ 6 := by
      have := hhit_interval 1 (by omega) (by omega); omega
    have hh2_le : h2 ≤ h1 + 6 := by
      have := hhit_interval (h1 + 1) (by omega) (by omega); omega
    have hh3_le : h3 ≤ h2 + 6 := by
      have := hhit_interval (h2 + 1) (by omega) (by omega); omega
    have hh4_le : h4 ≤ h3 + 6 := by
      have := hhit_interval (h3 + 1) (by omega) (by omega); omega
    have hh5_le : h5 ≤ h4 + 6 := by
      apply Decidable.byContradiction; intro hgt
      have := hhit_interval (h4 + 1) (by omega) (by omega); omega
    have hh5_ge : 23 ≤ h5 := by
      have := hhit_interval 23 (by omega) (by omega); omega
    -- Extract the missed 6-AP directly from `checkAllChains28_true`!
    have hc1 := List.all_eq_true.mp checkAllChains28_true (h1 - 1) (List.mem_range.mpr (by omega))
    have hc2 := List.all_eq_true.mp hc1 (h2 - h1 - 1) (List.mem_range.mpr (by omega))
    have hc3 := List.all_eq_true.mp hc2 (h3 - h2 - 1) (List.mem_range.mpr (by omega))
    have hc4 := List.all_eq_true.mp hc3 (h4 - h3 - 1) (List.mem_range.mpr (by omega))
    have hc5 := List.all_eq_true.mp hc4 (h5 - h4 - 1) (List.mem_range.mpr (by omega))
    have e1 : h1 - 1 + 1 = h1 := by omega
    have e2 : h1 + 1 + (h2 - h1 - 1) = h2 := by omega
    have e3 : h2 + 1 + (h3 - h2 - 1) = h3 := by omega
    have e4 : h3 + 1 + (h4 - h3 - 1) = h4 := by omega
    have e5 : h4 + 1 + (h5 - h4 - 1) = h5 := by omega
    dsimp only at hc5
    rw [e1, e2, e3, e4, e5, ite_eq_left_iff.mpr (fun hn => absurd ⟨hh5_ge, hb5.2⟩ hn)] at hc5
    unfold missesNonUnit6Ap28 at hc5
    rcases List.any_eq_true.mp hc5 with ⟨d, hd_mem, ha_any⟩
    rcases List.any_eq_true.mp ha_any with ⟨a0, ha0_mem, hcond⟩
    have hboth := Bool.and_eq_true_iff.mp hcond
    have hfit : (a0 + 1) + 5 * d ≤ 28 := of_decide_eq_true hboth.1
    have hd1 : 1 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl <;> omega
    rcases hSHit (a0 + 1) d ⟨hd1, by omega, hfit⟩ with ⟨i, hi, hm⟩
    have hnot := List.all_eq_true.mp hboth.2 i (List.mem_range.mpr hi)
    have hcont : [h1, h2, h3, h4, h5].contains (a0 + 1 + i * d) = true :=
      List.contains_iff_mem.mpr hm
    rw [hcont] at hnot
    simp at hnot
  · rcases diagonal_mixed_vdw_shift_lower_all_k (p := 5) (k := 6) isPrime_5 (by decide) with ⟨H, hHit, hlen⟩
    exact ⟨H, hHit, by omega⟩

end MetaFrontier.MixedVdW
