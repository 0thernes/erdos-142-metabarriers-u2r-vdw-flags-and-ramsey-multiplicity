/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Pillar 2 (KNOWN_RESULT_FORMALIZED + NEW_THEOREM):
1. Leng–Milićević (arXiv:2612.23392, Dec 14, 2026) Spectral-Positivity-Free Kelley–Meka
   Uniformity Norm `U^{2,2r}` over `ℤ/Nℤ`: exact identity `U^{2,2} = U²`, all-`r`
   power-mean monotonicity, and zero-Fourier physical-space 3-AP sifting for ALL `r ≥ 1`.
2. NEW Higher-Order Kelley–Meka Uniformity Norm `U^{3,2r}` (`U^{3,2} = U³`) and Sharp
   Weighted-Fiber Spectral-Positivity-Free 4-AP Sifting Theorem over all `ℤ/Nℤ` (`gcd(6,N)=1`).
3. Yao Zhi (arXiv:2612.25515, Dec 2, 2026) Weighted-Collision Cauchy–Schwarz,
   Double-Popular-Sum Core Truncation, and Exact Rational Fractional-Energy (`E_{2+θ}`)
   Log-Convexity over `Nat` (zero floats, zero `Real`, zero Mathlib).
-/

import MetaFrontier.Core

namespace MetaFrontier.KelleyMekaU2r

open MetaFrontier

/-! ## Section 1: Zero-Division Weighted Hölder Lemma in Pure `Nat` -/

/-- Product of all positive values `w x` along a list `l` (equals `1` if none). -/
def posProd {α : Type} (l : List α) (w : α → Nat) : Nat :=
  l.foldr (fun x acc => if 0 < w x then w x * acc else acc) 1

theorem posProd_pos {α : Type} (l : List α) (w : α → Nat) : 0 < posProd l w := by
  induction l with
  | nil => simp [posProd]
  | cons a t ih =>
    unfold posProd
    simp only [List.foldr_cons]
    by_cases h : 0 < w a
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      exact Nat.mul_pos h ih
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      exact ih

theorem dvd_posProd_of_mem {α : Type} (l : List α) (w : α → Nat) {x : α}
    (hx : x ∈ l) (hpos : 0 < w x) : w x ∣ posProd l w := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    unfold posProd
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hx with
    | inl heq =>
      subst heq
      rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn)]
      exact Nat.dvd_mul_right _ _
    | inr hmem =>
      have hd := ih hmem
      by_cases h : 0 < w a
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
        exact Nat.dvd_trans hd (Nat.dvd_mul_left _ _)
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
        exact hd

/-- **Pure-`Nat` Zero-Division Weighted Hölder / Sifting-Aggregation Lemma:**
    If `m ≥ 1` and for EVERY `x ∈ l`, `a(x)^m ≤ w(x)^{m-1} * U(x)`, then
    `(∑ a(x))^m ≤ (∑ w(x))^{m-1} * (∑ U(x))`.
    Proved with zero division, zero roots, zero floats, and zero `Classical.choice`! -/
theorem nat_weighted_holder {α : Type} (l : List α) (a w U : α → Nat)
    {m : Nat} (hm : 1 ≤ m)
    (hpt : ∀ x ∈ l, a x ^ m ≤ w x ^ (m - 1) * U x) :
    (sumList l a) ^ m ≤ (sumList l w) ^ (m - 1) * sumList l U := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.pow_one]
    apply sumList_le_sumList; intro x hx
    have h := hpt x hx
    simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.pow_one] using h
  · have hm2 : 2 ≤ m := by omega
    let P := posProd l w
    have hP_pos : 0 < P := posProd_pos l w
    let f : α → Nat := fun x => if 0 < w x then a x * (P / w x) else 0
    have hwf : sumList l (fun x => w x * f x) = P * sumList l a := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro x hx
      dsimp only [f]
      by_cases hpos : 0 < w x
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn)]
        have hdvd : w x ∣ P := dvd_posProd_of_mem l w hx hpos
        have hmul : w x * (P / w x) = P := Nat.mul_div_cancel' hdvd
        calc w x * (a x * (P / w x))
            = a x * (w x * (P / w x)) := Nat.mul_left_comm _ _ _
          _ = a x * P := by rw [hmul]
          _ = P * a x := Nat.mul_comm _ _
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hpos)]
        have hw0 : w x = 0 := by omega
        have ha0 : a x = 0 := by
          have hp := hpt x hx
          rw [hw0, Nat.zero_pow (by omega), Nat.zero_mul] at hp
          have hap0 : a x ^ m = 0 := by omega
          cases hax : a x with
          | zero => rfl
          | succ v =>
            rw [hax] at hap0
            exact absurd hap0 (Nat.ne_of_gt (Nat.pow_pos (Nat.succ_pos v)))
        rw [ha0, Nat.mul_zero, Nat.mul_zero]
    have hj := weighted_jensen_nat l w f m hm
    rw [hwf, Nat.mul_pow] at hj
    have hrhs : sumList l (fun x => w x * f x ^ m) ≤ P ^ m * sumList l U := by
      rw [← sumList_mul_left]
      apply sumList_le_sumList; intro x hx
      dsimp only [f]
      by_cases hpos : 0 < w x
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn)]
        have hdvd : w x ∣ P := dvd_posProd_of_mem l w hx hpos
        have hmul : w x * (P / w x) = P := Nat.mul_div_cancel' hdvd
        have hptx := hpt x hx
        calc w x * (a x * (P / w x)) ^ m
            = w x * (a x ^ m * (P / w x) ^ m) := by rw [Nat.mul_pow]
          _ ≤ w x * ((w x ^ (m - 1) * U x) * (P / w x) ^ m) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hptx)
          _ = (w x ^ m * (P / w x) ^ m) * U x := by
                have hwm : w x * w x ^ (m - 1) = w x ^ m := by
                  cases m with
                  | zero => omega
                  | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
                calc w x * (w x ^ (m - 1) * U x * (P / w x) ^ m)
                    = (w x * w x ^ (m - 1)) * (P / w x) ^ m * U x := by
                        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ = (w x ^ m * (P / w x) ^ m) * U x := by rw [hwm]
          _ = P ^ m * U x := by rw [← Nat.mul_pow, hmul]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hpos)]
        rw [Nat.zero_pow (by omega), Nat.mul_zero]
        exact Nat.zero_le _
    have hcomb : P ^ m * (sumList l a) ^ m ≤ P ^ m * ((sumList l w) ^ (m - 1) * sumList l U) := by
      calc P ^ m * (sumList l a) ^ m
          ≤ (sumList l w) ^ (m - 1) * sumList l (fun x => w x * f x ^ m) := hj
        _ ≤ (sumList l w) ^ (m - 1) * (P ^ m * sumList l U) := Nat.mul_le_mul_left _ hrhs
        _ = P ^ m * ((sumList l w) ^ (m - 1) * sumList l U) := Nat.mul_left_comm _ _ _
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hP_pos)

/-! ## Section 2: Leng–Milićević Kelley–Meka Uniformity Norm `U^{2,2r}` over `ℤ/Nℤ` -/

/-- Exact integer difference convolution `(f ∘ g)(h) = ∑_{x < N} f(x) g((x + h) % N)` on `ℤ/Nℤ`. -/
def diffConv (N : Nat) (f g : Nat → Int) (h : Nat) : Int :=
  sumInt (List.range N) (fun x => f x * g ((x + h) % N))

/-- Exact integer `2r`-th Kelley–Meka uniformity moment `‖f‖_{U^{2,2r}}^{4r} = ∑_{h < N} |(f ∘ f)(h)|^{2r}`. -/
def u2rMoment (N r : Nat) (f : Nat → Int) : Nat :=
  sumList (List.range N) (fun h => Int.natAbs (diffConv N f f h) ^ (2 * r))

/-- Exact Gowers `U²`-norm fourth power `∑_{x, h₁, h₂} f(x) f(x+h₁) f(x+h₂) f(x+h₁+h₂)` on `ℤ/Nℤ`. -/
def gowersU2 (N : Nat) (f : Nat → Int) : Int :=
  sumInt (List.range N) (fun x =>
    sumInt (List.range N) (fun h1 =>
      sumInt (List.range N) (fun h2 =>
        f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N))))

/-- Indicator `1_A(x) ∈ {0, 1}` as `Int` and `Nat` for `A : Nat → Bool`, plus cardinality `|A|`. -/
def indInt (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0
def indNat (A : Nat → Bool) (x : Nat) : Nat := if A x then 1 else 0
def cardBool (N : Nat) (A : Nat → Bool) : Nat := sumList (List.range N) (indNat A)

/-- **Theorem 2.1A (`u2r_eq_gowers_u2_at_r1`):** At `r = 1`, Leng–Milićević's `U^{2,2}` norm
    identically equals the Gowers `U²`-norm fourth power over EVERY `ℤ/Nℤ` (`N ≥ 1`)! -/
theorem u2r_eq_gowers_u2_at_r1 {N : Nat} (hN : 0 < N) (f : Nat → Int) :
    (u2rMoment N 1 f : Int) = gowersU2 N f := by
  unfold u2rMoment gowersU2
  rw [← sumInt_ofNat]
  have hstep1 : sumInt (List.range N) (fun h => ((Int.natAbs (diffConv N f f h) ^ (2 * 1) : Nat) : Int)) =
      sumInt (List.range N) (fun h => diffConv N f f h * diffConv N f f h) := by
    apply sumInt_congr; intro h _
    rw [Nat.mul_one, ← int_sq_eq_natAbs_sq, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [hstep1]
  have hexp : ∀ h : Nat, diffConv N f f h * diffConv N f f h =
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun y =>
        (f x * f ((x + h) % N)) * (f y * f ((y + h) % N)))) := by
    intro h
    unfold diffConv
    rw [← sumInt_mul_right]
    apply sumInt_congr; intro x _
    rw [← sumInt_mul_left]
  rw [sumInt_congr _ _ _ (fun h _ => hexp h)]
  rw [sumInt_swap]
  apply sumInt_congr; intro x hx
  have hxN : x < N := List.mem_range.mp hx
  apply sumInt_congr; intro h1 _
  -- Reindex `y` by `y = (x + h2) % N` via `sumInt_range_shift`!
  have hshift := sumInt_range_shift hN x (fun y =>
    (f x * f ((x + h1) % N)) * (f y * f ((y + h1) % N)))
  rw [← hshift]
  apply sumInt_congr; intro h2 _
  have hmod1 : (h2 + x) % N = (x + h2) % N := by rw [Nat.add_comm]
  have hmod2 : ((h2 + x) % N + h1) % N = (x + h1 + h2) % N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : h2 + x + h1 = x + h1 + h2 := by omega
    rw [this]
  rw [hmod2, hmod1]
  simp [Int.mul_assoc]

/-- **Theorem 2.1B (`u2r_moment_monotonicity`):** Universal all-`r` power-mean monotonicity of the
    Kelley–Meka uniformity norm: for EVERY `N ≥ 1`, `1 ≤ r₁ ≤ r₂`, and `f : Nat → Int`,
    `u2rMoment(N, r₁, f)^{r₂} ≤ N^{r₂ - r₁} · u2rMoment(N, r₂, f)^{r₁}`! -/
theorem u2r_moment_monotonicity (N : Nat) {r1 r2 : Nat} (hr : r1 ≤ r2) (f : Nat → Int) :
    (u2rMoment N r1 f) ^ r2 ≤ N ^ (r2 - r1) * (u2rMoment N r2 f) ^ r1 := by
  let a : Nat → Nat := fun h => Int.natAbs (diffConv N f f h) ^ 2
  have hlog := power_sum_general_log_convex (List.range N) a (k1 := 0) (k := r1) (k2 := r2)
    (Nat.zero_le r1) hr
  simp only [Nat.sub_zero] at hlog
  have h0 : sumList (List.range N) (fun x => a x ^ 0) = N := by
    have hc : sumList (List.range N) (fun x => a x ^ 0) = sumList (List.range N) (fun _ => 1) :=
      sumList_congr _ _ _ (fun _ _ => Nat.pow_zero _)
    rw [hc, sumList_const, List.length_range, Nat.mul_one]
  have h1 : sumList (List.range N) (fun x => a x ^ r1) = u2rMoment N r1 f := by
    unfold u2rMoment
    apply sumList_congr; intro x _
    dsimp only [a]; rw [← Nat.pow_mul]
  have h2 : sumList (List.range N) (fun x => a x ^ r2) = u2rMoment N r2 f := by
    unfold u2rMoment
    apply sumList_congr; intro x _
    dsimp only [a]; rw [← Nat.pow_mul]
  rw [h0, h1, h2] at hlog
  exact hlog

/-! ## Section 3: Spectral-Positivity-Free 3-AP Sifting (`arXiv:2612.23392`) -/

/-- Exact 3-AP multilinear form `T₃(f, g, h) = ∑_{x, d < N} f(x) g(x+d) h(x+2d)` on `ℤ/Nℤ`. -/
def ap3Form (N : Nat) (f g h : Nat → Int) : Int :=
  sumInt (List.range N) (fun x =>
    sumInt (List.range N) (fun d =>
      f x * g ((x + d) % N) * h ((x + 2 * d) % N)))

/-- Exact physical-space Cauchy–Schwarz identity for `T₃` over ANY odd `ℤ/Nℤ` (`gcd(2, N) = 1`),
    with ZERO Fourier transforms and ZERO complex numbers! -/
theorem ap3_cauchy_schwarz_diffConv {N : Nat} (hN : 0 < N) (hodd : Nat.gcd 2 N = 1)
    (f g h : Nat → Int) :
    (ap3Form N f g h) ^ 2 ≤
    sumInt (List.range N) (fun u => g u ^ 2) *
    sumInt (List.range N) (fun k => diffConv N f f k * diffConv N h h k) := by
  -- Step 1: Reindex (x, d) -> (u = (x + d) % N, d), so x = (u + (N - d)) % N, x + 2d = (u + d) % N
  have hrew : ap3Form N f g h =
      sumInt (List.range N) (fun u =>
        g u * sumInt (List.range N) (fun d => f ((u + (N - d)) % N) * h ((u + d) % N))) := by
    unfold ap3Form
    rw [sumInt_swap]
    have hshift : sumInt (List.range N) (fun d =>
        sumInt (List.range N) (fun x => f x * g ((x + d) % N) * h ((x + 2 * d) % N))) =
        sumInt (List.range N) (fun d =>
        sumInt (List.range N) (fun u => f ((u + (N - d)) % N) * g u * h ((u + d) % N))) := by
      apply sumInt_congr; intro d hd
      have hdN : d < N := List.mem_range.mp hd
      have hsh := sumInt_range_shift hN (N - d) (fun x => f x * g ((x + d) % N) * h ((x + 2 * d) % N))
      rw [← hsh]
      apply sumInt_congr; intro u hu
      have huN : u < N := List.mem_range.mp hu
      have e1 : ((u + (N - d)) % N + d) % N = u := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : u + (N - d) + d = u + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt huN]
      have e2 : ((u + (N - d)) % N + 2 * d) % N = (u + d) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : u + (N - d) + 2 * d = (u + d) + N := by omega
        rw [this, Nat.add_mod_right]
      rw [e1, e2]
    rw [hshift, sumInt_swap]
    apply sumInt_congr; intro u _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro d _
    simp [Int.mul_assoc, Int.mul_left_comm]
  rw [hrew]
  -- Step 2: Apply Cauchy–Schwarz in `u`!
  have hcs := cauchy_schwarz_int (List.range N) g
    (fun u => sumInt (List.range N) (fun d => f ((u + (N - d)) % N) * h ((u + d) % N)))
  -- Step 3: Show the second factor equals `∑_k (f ∘ f)(k) * (h ∘ h)(k)`!
  have hsq_eq : sumInt (List.range N) (fun u =>
      (sumInt (List.range N) (fun d => f ((u + (N - d)) % N) * h ((u + d) % N))) ^ 2) =
      sumInt (List.range N) (fun k => diffConv N f f k * diffConv N h h k) := by
    -- Expand square as double sum over (d1, d2), then shift d2 = (d1 + (N - k)) % N
    have hexp : ∀ u : Nat,
        (sumInt (List.range N) (fun d => f ((u + (N - d)) % N) * h ((u + d) % N))) ^ 2 =
        sumInt (List.range N) (fun d1 => sumInt (List.range N) (fun k =>
          (f ((u + (N - d1)) % N) * f (((u + (N - d1)) % N + k) % N)) *
          (h ((u + d1) % N) * h (((u + d1) % N + (N - k)) % N)))) := by
      intro u
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, ← sumInt_mul_right]
      apply sumInt_congr; intro d1 hd1
      have hd1N : d1 < N := List.mem_range.mp hd1
      rw [← sumInt_mul_left]
      -- Reindex d2 via bijection `k ↦ (d1 + (N - k)) % N` (composition of neg and shift!)
      have hsh1 := sumInt_range_shift hN d1 (fun z =>
        (f ((u + (N - d1)) % N) * h ((u + d1) % N)) *
        (f ((u + (N - z)) % N) * h ((u + z) % N)))
      have hneg := sumInt_range_neg hN (fun w =>
        (f ((u + (N - d1)) % N) * h ((u + d1) % N)) *
        (f ((u + (N - (w + d1) % N)) % N) * h ((u + (w + d1) % N) % N)))
      rw [← hsh1, ← hneg]
      apply sumInt_congr; intro k hk
      have hkN : k < N := List.mem_range.mp hk
      let d2 := ((N - k % N) % N + d1) % N
      have hd2N : d2 < N := Nat.mod_lt _ hN
      have hd2_add : (d2 + k) % N = d1 := by
        dsimp only [d2]
        rw [Nat.mod_eq_of_lt hkN]
        by_cases hk0 : k = 0
        · subst hk0; simp [Nat.mod_eq_of_lt hd1N]
        · have hlt : N - k < N := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : N - k + d1 + k = d1 + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd1N]
      have hf_eq : (u + (N - d2)) % N = ((u + (N - d1)) % N + k) % N := by
        rw [Nat.add_mod ((u + (N - d1)) % N) k, Nat.mod_mod, ← Nat.add_mod]
        have h1 : ((u + (N - d2)) % N + d2) % N = u % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + (N - d2) + d2 = u + N := by omega
          rw [this, Nat.add_mod_right]
        have h2 : ((u + (N - d1) + k) % N + d2) % N = u % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hstep : (u + (N - d1) + (k + d2)) % N = (u + (N - d1) + d1) % N := by
            rw [Nat.add_mod (u + (N - d1)) (k + d2), Nat.add_comm k d2, hd2_add,
                Nat.add_mod (u + (N - d1)) d1, Nat.mod_eq_of_lt hd1N]
          have : u + (N - d1) + k + d2 = u + (N - d1) + (k + d2) := by omega
          rw [this, hstep]
          have : u + (N - d1) + d1 = u + N := by omega
          rw [this, Nat.add_mod_right]
        -- Both sides are < N and congruent mod N when adding d2!
        have hltA : (u + (N - d2)) % N < N := Nat.mod_lt _ hN
        have hltB : (u + (N - d1) + k) % N < N := Nat.mod_lt _ hN
        -- Subtract d2 mod N:
        have hcancel : ∀ a b : Nat, a < N → b < N → (a + d2) % N = (b + d2) % N → a = b := by
          intro a b ha hb heq
          have ha' : (a + d2 + (N - d2)) % N = a := by
            have : a + d2 + (N - d2) = a + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          have hb' : (b + d2 + (N - d2)) % N = b := by
            have : b + d2 + (N - d2) = b + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          rw [← ha', ← hb', Nat.add_mod (a + d2), Nat.add_mod (b + d2), heq]
        exact hcancel _ _ hltA hltB (h1.trans h2.symm)
      have hh_eq : (u + d2) % N = ((u + d1) % N + (N - k)) % N := by
        rw [Nat.add_mod ((u + d1) % N) (N - k), Nat.mod_mod, ← Nat.add_mod]
        have h1 : ((u + d2) % N + k) % N = (u + d1) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + d2 + k = u + (d2 + k) := by omega
          rw [this, Nat.add_mod u (d2 + k), hd2_add, Nat.add_mod u d1, Nat.mod_eq_of_lt hd1N]
        have h2 : ((u + d1 + (N - k)) % N + k) % N = (u + d1) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + d1 + (N - k) + k = u + d1 + N := by omega
          rw [this, Nat.add_mod_right]
        have hltA : (u + d2) % N < N := Nat.mod_lt _ hN
        have hltB : (u + d1 + (N - k)) % N < N := Nat.mod_lt _ hN
        have hcancel : ∀ a b : Nat, a < N → b < N → (a + k) % N = (b + k) % N → a = b := by
          intro a b ha hb heq
          have ha' : (a + k + (N - k)) % N = a := by
            have : a + k + (N - k) = a + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          have hb' : (b + k + (N - k)) % N = b := by
            have : b + k + (N - k) = b + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          rw [← ha', ← hb', Nat.add_mod (a + k), Nat.add_mod (b + k), heq]
        exact hcancel _ _ hltA hltB (h1.trans h2.symm)
      change (f ((u + (N - d1)) % N) * h ((u + d1) % N)) *
             (f ((u + (N - d2)) % N) * h ((u + d2) % N)) = _
      rw [hf_eq, hh_eq]
      simp [Int.mul_assoc, Int.mul_left_comm]
    rw [sumInt_congr _ _ _ (fun u _ => hexp u)]
    -- Swap `k` to the outermost sum!
    rw [sumInt_swap]
    have hswap2 : sumInt (List.range N) (fun d1 =>
        sumInt (List.range N) (fun u => sumInt (List.range N) (fun k =>
          (f ((u + (N - d1)) % N) * f (((u + (N - d1)) % N + k) % N)) *
          (h ((u + d1) % N) * h (((u + d1) % N + (N - k)) % N))))) =
        sumInt (List.range N) (fun k =>
        sumInt (List.range N) (fun d1 => sumInt (List.range N) (fun u =>
          (f ((u + (N - d1)) % N) * f (((u + (N - d1)) % N + k) % N)) *
          (h ((u + d1) % N) * h (((u + d1) % N + (N - k)) % N))))) := by
      calc _ = sumInt (List.range N) (fun d1 =>
            sumInt (List.range N) (fun k => sumInt (List.range N) (fun u =>
              (f ((u + (N - d1)) % N) * f (((u + (N - d1)) % N + k) % N)) *
              (h ((u + d1) % N) * h (((u + d1) % N + (N - k)) % N))))) := by
            apply sumInt_congr; intro d1 _; exact sumInt_swap _ _ _
        _ = _ := sumInt_swap _ _ _
    rw [hswap2]
    apply sumInt_congr; intro k hk
    have hkN : k < N := List.mem_range.mp hk
    -- For fixed `k`: reindex `u` by `a = (u + (N - d1)) % N` (shift by `d1`), so `u + d1 = a + 2*d1`!
    -- Then reindex `d1` by `b = (a + 2*d1) % N` using `gcd(2, N) = 1` (`sumInt_range_mul_coprime` + shift)!
    have hinner : sumInt (List.range N) (fun d1 => sumInt (List.range N) (fun u =>
        (f ((u + (N - d1)) % N) * f (((u + (N - d1)) % N + k) % N)) *
        (h ((u + d1) % N) * h (((u + d1) % N + (N - k)) % N)))) =
        sumInt (List.range N) (fun a => sumInt (List.range N) (fun b =>
          (f a * f ((a + k) % N)) * (h b * h ((b + (N - k)) % N)))) := by
      have hsh_u : sumInt (List.range N) (fun d1 => sumInt (List.range N) (fun u =>
          (f ((u + (N - d1)) % N) * f (((u + (N - d1)) % N + k) % N)) *
          (h ((u + d1) % N) * h (((u + d1) % N + (N - k)) % N)))) =
          sumInt (List.range N) (fun d1 => sumInt (List.range N) (fun a =>
            (f a * f ((a + k) % N)) *
            (h ((a + 2 * d1) % N) * h (((a + 2 * d1) % N + (N - k)) % N)))) := by
        apply sumInt_congr; intro d1 hd1
        have hd1N : d1 < N := List.mem_range.mp hd1
        have hsh := sumInt_range_shift hN d1 (fun u =>
          (f ((u + (N - d1)) % N) * f (((u + (N - d1)) % N + k) % N)) *
          (h ((u + d1) % N) * h (((u + d1) % N + (N - k)) % N)))
        rw [← hsh]
        apply sumInt_congr; intro a ha
        have haN : a < N := List.mem_range.mp ha
        have e1 : ((a + d1) % N + (N - d1)) % N = a := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a + d1 + (N - d1) = a + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt haN]
        have e2 : ((a + d1) % N + d1) % N = (a + 2 * d1) % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a + d1 + d1 = a + 2 * d1 := by omega
          rw [this]
        rw [e1, e2]
      rw [hsh_u, sumInt_swap]
      apply sumInt_congr; intro a _
      -- Reindex `d1 ↦ (a + 2 * d1) % N`: first `sumInt_range_mul_coprime` by `2`, then shift by `a`!
      have hsh_b := sumInt_range_shift hN a (fun b =>
        (f a * f ((a + k) % N)) * (h b * h ((b + (N - k)) % N)))
      have hmul2 := sumInt_range_mul_coprime hN hodd (fun z =>
        (f a * f ((a + k) % N)) * (h ((z + a) % N) * h (((z + a) % N + (N - k)) % N)))
      rw [← hsh_b, ← hmul2]
      apply sumInt_congr; intro d1 _
      have e1 : ((2 * d1) % N + a) % N = (a + 2 * d1) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
      rw [e1]
    rw [hinner]
    -- Factor product and shift `b ↦ (b + k) % N` to turn `h(b) h(b - k)` into `h(b) h(b + k)`!
    have hfac : sumInt (List.range N) (fun a => sumInt (List.range N) (fun b =>
        (f a * f ((a + k) % N)) * (h b * h ((b + (N - k)) % N)))) =
        diffConv N f f k * sumInt (List.range N) (fun b => h b * h ((b + (N - k)) % N)) := by
      have : sumInt (List.range N) (fun a => sumInt (List.range N) (fun b =>
          (f a * f ((a + k) % N)) * (h b * h ((b + (N - k)) % N)))) =
          sumInt (List.range N) (fun a =>
            (f a * f ((a + k) % N)) * sumInt (List.range N) (fun b => h b * h ((b + (N - k)) % N))) := by
        apply sumInt_congr; intro a _; exact sumInt_mul_left _ _ _
      rw [this, sumInt_mul_right]; rfl
    rw [hfac]
    congr 1
    have hshk := sumInt_range_shift hN k (fun b => h b * h ((b + (N - k)) % N))
    rw [← hshk]
    unfold diffConv
    apply sumInt_congr; intro b hb
    have hbN : b < N := List.mem_range.mp hb
    have e1 : ((b + k) % N + (N - k)) % N = b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b + k + (N - k) = b + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hbN]
    rw [e1, Int.mul_comm]
  rw [hsq_eq] at hcs
  exact hcs

/-- Indicator difference convolution `r_C(k) = (1_C ∘ 1_C)(k)` in `Nat`. -/
def diffConvBool (N : Nat) (C : Nat → Bool) (k : Nat) : Nat :=
  sumList (List.range N) (fun x => indNat C x * indNat C ((x + k) % N))

theorem diffConv_indInt_eq (N : Nat) (C : Nat → Bool) (k : Nat) :
    diffConv N (indInt C) (indInt C) k = (diffConvBool N C k : Int) := by
  unfold diffConv diffConvBool
  rw [← sumInt_ofNat]
  apply sumInt_congr; intro x _
  unfold indInt indNat
  cases C x <;> cases C ((x + k) % N) <;> rfl

theorem sum_diffConvBool {N : Nat} (hN : 0 < N) (C : Nat → Bool) :
    sumList (List.range N) (diffConvBool N C) = (cardBool N C) ^ 2 := by
  unfold diffConvBool cardBool
  rw [sumList_swap]
  have h1 : ∀ x ∈ List.range N,
      sumList (List.range N) (fun k => indNat C x * indNat C ((x + k) % N)) =
      indNat C x * sumList (List.range N) (indNat C) := by
    intro x _
    rw [sumList_mul_left]
    congr 1
    have hsh := sumInt_range_shift hN x (fun y => (indNat C y : Int))
    rw [sumInt_ofNat, sumInt_ofNat] at hsh
    have hcomm : sumList (List.range N) (fun k => indNat C ((x + k) % N)) =
                 sumList (List.range N) (fun k => indNat C ((k + x) % N)) :=
      sumList_congr _ _ _ (fun k _ => by rw [Nat.add_comm])
    rw [hcomm]; exact Int.ofNat.inj hsh
  rw [sumList_congr _ _ _ h1, sumList_mul_right, Nat.pow_succ, Nat.pow_one]

theorem diffConvBool_le_card (N : Nat) (C : Nat → Bool) (k : Nat) :
    diffConvBool N C k ≤ cardBool N C := by
  unfold diffConvBool cardBool
  apply sumList_le_sumList; intro x _
  unfold indNat
  cases C x <;> cases C ((x + k) % N) <;> decide

theorem sumInt_indInt_sq (N : Nat) (B : Nat → Bool) :
    sumInt (List.range N) (fun u => indInt B u ^ 2) = (cardBool N B : Int) := by
  unfold cardBool
  rw [← sumInt_ofNat]
  apply sumInt_congr; intro u _
  unfold indInt indNat
  cases B u <;> decide

/-- **HEADLINE THEOREM 2.2 (Leng–Milićević Spectral-Positivity-Free All-`r` 3-AP Sifting Theorem):**
    For EVERY odd `N ≥ 1`, EVERY `r ≥ 1`, EVERY `f : Nat → Int`, and EVERY subsets `B, C ⊆ ℤ/Nℤ`:
      `|T₃(f, 1_B, 1_C)|^{4r} ≤ |B|^{2r} · |C|^{4r - 1} · ‖f‖_{U^{2,2r}}^{4r}`
    with ZERO Fourier analysis, ZERO spectral positivity, and ZERO complex numbers! -/
theorem leng_milicevic_u2r_3ap_sifting_all_r {N r : Nat}
    (hN : 0 < N) (hodd : Nat.gcd 2 N = 1) (hr : 1 ≤ r)
    (f : Nat → Int) (B C : Nat → Bool) :
    (Int.natAbs (ap3Form N f (indInt B) (indInt C))) ^ (4 * r) ≤
    (cardBool N B) ^ (2 * r) * (cardBool N C) ^ (4 * r - 1) * u2rMoment N r f := by
  have hcs := ap3_cauchy_schwarz_diffConv hN hodd f (indInt B) (indInt C)
  rw [sumInt_indInt_sq] at hcs
  -- Convert `ap3Form^2 ≤ |B| * ∑ (f∘f)(k) * r_C(k)` to `Nat` via `natAbs`:
  have hnat2 : Int.natAbs (ap3Form N f (indInt B) (indInt C)) ^ 2 ≤
      cardBool N B * sumList (List.range N) (fun k => diffConvBool N C k * Int.natAbs (diffConv N f f k)) := by
    have hsum_abs : sumInt (List.range N) (fun k => diffConv N f f k * diffConv N (indInt C) (indInt C) k) ≤
        (sumList (List.range N) (fun k => diffConvBool N C k * Int.natAbs (diffConv N f f k)) : Int) := by
      rw [← sumInt_ofNat]
      apply sumInt_le_sumInt; intro k _
      rw [diffConv_indInt_eq, Int.natCast_mul]
      have h1 : diffConv N f f k ≤ (Int.natAbs (diffConv N f f k) : Int) := by
        cases diffConv N f f k <;> omega
      rw [Int.mul_comm ((diffConvBool N C k : Nat) : Int)]
      exact Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
    have hbound : (ap3Form N f (indInt B) (indInt C)) ^ 2 ≤
        ((cardBool N B * sumList (List.range N) (fun k => diffConvBool N C k * Int.natAbs (diffConv N f f k)) : Nat) : Int) := by
      rw [Int.natCast_mul]
      exact Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hsum_abs (Int.natCast_nonneg _))
    rw [int_sq_eq_natAbs_sq] at hbound
    exact Int.ofNat_le.mp hbound
  -- Raise to power `2 * r`:
  have hpow2r := Nat.pow_le_pow_left hnat2 (2 * r)
  rw [← Nat.pow_mul, show 2 * (2 * r) = 4 * r by omega, Nat.mul_pow] at hpow2r
  -- Apply `weighted_jensen_nat` with weight `w(k) = diffConvBool N C k` and exponent `2 * r`:
  have hj := weighted_jensen_nat (List.range N) (diffConvBool N C)
    (fun k => Int.natAbs (diffConv N f f k)) (2 * r) (by omega)
  rw [sum_diffConvBool hN C] at hj
  have hcap : sumList (List.range N) (fun k => diffConvBool N C k * Int.natAbs (diffConv N f f k) ^ (2 * r)) ≤
      cardBool N C * u2rMoment N r f := by
    unfold u2rMoment
    rw [← sumList_mul_left]
    apply sumList_le_sumList; intro k _
    exact Nat.mul_le_mul_right _ (diffConvBool_le_card N C k)
  have hC_exp : ((cardBool N C) ^ 2) ^ (2 * r - 1) * cardBool N C = (cardBool N C) ^ (4 * r - 1) := by
    rw [← Nat.pow_mul, ← Nat.pow_succ]
    congr 1; omega
  calc Int.natAbs (ap3Form N f (indInt B) (indInt C)) ^ (4 * r)
      ≤ (cardBool N B) ^ (2 * r) *
        (sumList (List.range N) (fun k => diffConvBool N C k * Int.natAbs (diffConv N f f k))) ^ (2 * r) := hpow2r
    _ ≤ (cardBool N B) ^ (2 * r) *
        (((cardBool N C) ^ 2) ^ (2 * r - 1) *
         sumList (List.range N) (fun k => diffConvBool N C k * Int.natAbs (diffConv N f f k) ^ (2 * r))) :=
          Nat.mul_le_mul_left _ hj
    _ ≤ (cardBool N B) ^ (2 * r) * (((cardBool N C) ^ 2) ^ (2 * r - 1) * (cardBool N C * u2rMoment N r f)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcap)
    _ = (cardBool N B) ^ (2 * r) * (cardBool N C) ^ (4 * r - 1) * u2rMoment N r f := by
          rw [← Nat.mul_assoc ((cardBool N C ^ 2) ^ (2 * r - 1)), hC_exp, Nat.mul_assoc]

/-! ## Section 4: NEW Higher-Order Kelley–Meka Norm `U^{3,2r}` & Sharp 4-AP Sifting Theorem -/

/-- Multiplicative derivative `(Δ_k f)(x) = f(x) * f((x + k) % N)` on `ℤ/Nℤ`. -/
def mulDeriv (N : Nat) (f : Nat → Int) (k x : Nat) : Int :=
  f x * f ((x + k) % N)

/-- **NEW** Higher-Order Kelley–Meka Uniformity Moment:
    `‖f‖_{U^{3,2r}}^{8r} := ∑_{k < N} ‖Δ_k f‖_{U^{2,2r}}^{4r}`. -/
def u3rMoment (N r : Nat) (f : Nat → Int) : Nat :=
  sumList (List.range N) (fun k => u2rMoment N r (mulDeriv N f k))

/-- Exact Gowers `U³`-norm eighth power `∑_k ‖Δ_k f‖_{U²}^4` on `ℤ/Nℤ`. -/
def gowersU3 (N : Nat) (f : Nat → Int) : Int :=
  sumInt (List.range N) (fun k => gowersU2 N (mulDeriv N f k))

/-- **Theorem 2.3A (`u3r_eq_gowers_u3_at_r1`):** At `r = 1`, `U^{3,2}` recovers Gowers `U³` identically! -/
theorem u3r_eq_gowers_u3_at_r1 {N : Nat} (hN : 0 < N) (f : Nat → Int) :
    (u3rMoment N 1 f : Int) = gowersU3 N f := by
  unfold u3rMoment gowersU3
  rw [← sumInt_ofNat]
  apply sumInt_congr; intro k _
  exact u2r_eq_gowers_u2_at_r1 hN (mulDeriv N f k)

/-- Exact 4-AP multilinear form `T₄(f, g, h, w) = ∑_{x, d < N} f(x) g(x+d) h(x+2d) w(x+3d)` on `ℤ/Nℤ`. -/
def ap4Form (N : Nat) (f g h w : Nat → Int) : Int :=
  sumInt (List.range N) (fun x =>
    sumInt (List.range N) (fun d =>
      f x * g ((x + d) % N) * h ((x + 2 * d) % N) * w ((x + 3 * d) % N)))

/-- Shifted fiber intersection `A ∩ (A - s)` as a `Bool` indicator on `ℤ/Nℤ`. -/
def fiberBool (N : Nat) (A : Nat → Bool) (s x : Nat) : Bool :=
  A x && A ((x + s) % N)

theorem cardBool_fiberBool_le (N : Nat) (A : Nat → Bool) (s : Nat) :
    cardBool N (fiberBool N A s) ≤ cardBool N A := by
  unfold cardBool
  apply sumList_le_sumList; intro x _
  unfold indNat fiberBool
  cases A x <;> cases A ((x + s) % N) <;> decide

theorem sum_cardBool_fiberBool {N : Nat} (hN : 0 < N) (A : Nat → Bool) :
    sumList (List.range N) (fun s => cardBool N (fiberBool N A s)) = (cardBool N A) ^ 2 := by
  have heq : ∀ s : Nat, cardBool N (fiberBool N A s) = diffConvBool N A s := by
    intro s
    unfold cardBool diffConvBool
    apply sumList_congr; intro x _
    unfold indNat fiberBool
    cases A x <;> cases A ((x + s) % N) <;> rfl
  rw [sumList_congr _ _ _ (fun s _ => heq s)]
  exact sum_diffConvBool hN A

theorem indInt_fiberBool (N : Nat) (A : Nat → Bool) (s x : Nat) :
    indInt (fiberBool N A s) x = indInt A x * indInt A ((x + s) % N) := by
  unfold indInt fiberBool
  cases A x <;> cases A ((x + s) % N) <;> rfl

/-- Step-1 Cauchy–Schwarz reduction from `T₄` to a fiber sum of 3-AP forms `T₃(Δ_{3k} f, B_{2k}, C_k)`. -/
theorem ap4_cauchy_schwarz_to_ap3_fibers {N : Nat} (hN : 0 < N)
    (f : Nat → Int) (B C D : Nat → Bool) :
    (ap4Form N f (indInt B) (indInt C) (indInt D)) ^ 2 ≤
    (cardBool N D : Int) *
    sumInt (List.range N) (fun k =>
      ap3Form N (mulDeriv N f ((3 * k) % N))
        (indInt (fiberBool N B ((2 * k) % N)))
        (indInt (fiberBool N C k))) := by
  -- Reindex `x` by `u = (x + 3*d) % N` (so `x = (u + (N - (3*d)%N)) % N`):
  have hrew : ap4Form N f (indInt B) (indInt C) (indInt D) =
      sumInt (List.range N) (fun u =>
        indInt D u * sumInt (List.range N) (fun d =>
          f ((u + (N - (3 * d) % N)) % N) *
          indInt B ((u + (N - (2 * d) % N)) % N) *
          indInt C ((u + (N - d)) % N))) := by
    unfold ap4Form
    rw [sumInt_swap]
    have hsh : sumInt (List.range N) (fun d =>
        sumInt (List.range N) (fun x =>
          f x * indInt B ((x + d) % N) * indInt C ((x + 2 * d) % N) * indInt D ((x + 3 * d) % N))) =
        sumInt (List.range N) (fun d =>
        sumInt (List.range N) (fun u =>
          f ((u + (N - (3 * d) % N)) % N) *
          indInt B ((u + (N - (2 * d) % N)) % N) *
          indInt C ((u + (N - d)) % N) * indInt D u)) := by
      apply sumInt_congr; intro d hd
      have hdN : d < N := List.mem_range.mp hd
      have hs := sumInt_range_shift hN (N - (3 * d) % N) (fun x =>
        f x * indInt B ((x + d) % N) * indInt C ((x + 2 * d) % N) * indInt D ((x + 3 * d) % N))
      rw [← hs]
      apply sumInt_congr; intro u hu
      have huN : u < N := List.mem_range.mp hu
      have h3lt : (3 * d) % N < N := Nat.mod_lt _ hN
      have h2lt : (2 * d) % N < N := Nat.mod_lt _ hN
      have e3 : ((u + (N - (3 * d) % N)) % N + 3 * d) % N = u := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hdiv : 3 * d = N * (3 * d / N) + (3 * d) % N := (Nat.div_add_mod (3 * d) N).symm
        have hsum : u + (N - (3 * d) % N) + 3 * d = u + N * (3 * d / N + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huN]
      have e2 : ((u + (N - (3 * d) % N)) % N + 2 * d) % N = (u + (N - d)) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hdiv : 3 * d = N * (3 * d / N) + (3 * d) % N := (Nat.div_add_mod (3 * d) N).symm
        have hsum : u + (N - (3 * d) % N) + 2 * d + d = u + (N - d) + d + N * (3 * d / N) := by omega
        -- Check congruence mod N directly via adding `d`:
        have hadd1 : ((u + (N - (3 * d) % N) + 2 * d) % N + d) % N = u := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + (N - (3 * d) % N) + 2 * d + d = u + N * (3 * d / N + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huN]
        have hadd2 : ((u + (N - d)) % N + d) % N = u := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + (N - d) + d = u + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt huN]
        have hltA : (u + (N - (3 * d) % N) + 2 * d) % N < N := Nat.mod_lt _ hN
        have hltB : (u + (N - d)) % N < N := Nat.mod_lt _ hN
        have hA : ((u + (N - (3 * d) % N) + 2 * d) % N + d + (N - d)) % N =
                  (u + (N - (3 * d) % N) + 2 * d) % N := by
          have : (u + (N - (3 * d) % N) + 2 * d) % N + d + (N - d) =
                 (u + (N - (3 * d) % N) + 2 * d) % N + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltA]
        have hB : ((u + (N - d)) % N + d + (N - d)) % N = (u + (N - d)) % N := by
          have : (u + (N - d)) % N + d + (N - d) = (u + (N - d)) % N + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltB]
        rw [← hA, ← hB, Nat.add_mod ((u + (N - (3 * d) % N) + 2 * d) % N + d),
            Nat.add_mod ((u + (N - d)) % N + d), hadd1, hadd2]
      have e1 : ((u + (N - (3 * d) % N)) % N + d) % N = (u + (N - (2 * d) % N)) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hdiv3 : 3 * d = N * (3 * d / N) + (3 * d) % N := (Nat.div_add_mod (3 * d) N).symm
        have hdiv2 : 2 * d = N * (2 * d / N) + (2 * d) % N := (Nat.div_add_mod (2 * d) N).symm
        have hadd1 : ((u + (N - (3 * d) % N) + d) % N + (2 * d) % N) % N = u := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + (N - (3 * d) % N) + d + (2 * d) % N + N * (2 * d / N) =
                 u + N * (3 * d / N + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          have h1 : (u + (N - (3 * d) % N) + d + (2 * d) % N) % N =
                    (u + (N - (3 * d) % N) + d + (2 * d) % N + N * (2 * d / N)) % N :=
            (Nat.add_mul_mod_self_left _ N (2 * d / N)).symm
          rw [h1, this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huN]
        have hadd2 : ((u + (N - (2 * d) % N)) % N + (2 * d) % N) % N = u := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + (N - (2 * d) % N) + (2 * d) % N = u + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt huN]
        have hltA : (u + (N - (3 * d) % N) + d) % N < N := Nat.mod_lt _ hN
        have hltB : (u + (N - (2 * d) % N)) % N < N := Nat.mod_lt _ hN
        have hA : ((u + (N - (3 * d) % N) + d) % N + (2 * d) % N + (N - (2 * d) % N)) % N =
                  (u + (N - (3 * d) % N) + d) % N := by
          have : (u + (N - (3 * d) % N) + d) % N + (2 * d) % N + (N - (2 * d) % N) =
                 (u + (N - (3 * d) % N) + d) % N + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltA]
        have hB : ((u + (N - (2 * d) % N)) % N + (2 * d) % N + (N - (2 * d) % N)) % N =
                  (u + (N - (2 * d) % N)) % N := by
          have : (u + (N - (2 * d) % N)) % N + (2 * d) % N + (N - (2 * d) % N) =
                 (u + (N - (2 * d) % N)) % N + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltB]
        rw [← hA, ← hB, Nat.add_mod ((u + (N - (3 * d) % N) + d) % N + (2 * d) % N),
            Nat.add_mod ((u + (N - (2 * d) % N)) % N + (2 * d) % N), hadd1, hadd2]
      rw [e1, e2, e3]
    rw [hsh, sumInt_swap]
    apply sumInt_congr; intro u _
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro d _
    simp [Int.mul_assoc, Int.mul_comm]
  rw [hrew]
  have hcs := cauchy_schwarz_int (List.range N) (indInt D) (fun u =>
    sumInt (List.range N) (fun d =>
      f ((u + (N - (3 * d) % N)) % N) *
      indInt B ((u + (N - (2 * d) % N)) % N) *
      indInt C ((u + (N - d)) % N)))
  rw [sumInt_indInt_sq] at hcs
  -- Show second factor = ∑_k T₃(Δ_{3k} f, B_{2k}, C_k)!
  have hsq_eq : sumInt (List.range N) (fun u =>
      (sumInt (List.range N) (fun d =>
        f ((u + (N - (3 * d) % N)) % N) *
        indInt B ((u + (N - (2 * d) % N)) % N) *
        indInt C ((u + (N - d)) % N))) ^ 2) =
      sumInt (List.range N) (fun k =>
        ap3Form N (mulDeriv N f ((3 * k) % N))
          (indInt (fiberBool N B ((2 * k) % N)))
          (indInt (fiberBool N C k))) := by
    -- Expand square as double sum over (d1, d2), shift d2 = (d1 + (N - k)) % N, then shift u = (x + 3*d1) % N!
    have hexp : ∀ u : Nat,
        (sumInt (List.range N) (fun d =>
          f ((u + (N - (3 * d) % N)) % N) *
          indInt B ((u + (N - (2 * d) % N)) % N) *
          indInt C ((u + (N - d)) % N))) ^ 2 =
        sumInt (List.range N) (fun d1 => sumInt (List.range N) (fun k =>
          mulDeriv N f ((3 * k) % N) ((u + (N - (3 * d1) % N)) % N) *
          indInt (fiberBool N B ((2 * k) % N)) ((u + (N - (2 * d1) % N)) % N) *
          indInt (fiberBool N C k) ((u + (N - d1)) % N))) := by
      intro u
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, ← sumInt_mul_right]
      apply sumInt_congr; intro d1 hd1
      have hd1N : d1 < N := List.mem_range.mp hd1
      rw [← sumInt_mul_left]
      have hsh1 := sumInt_range_shift hN d1 (fun z =>
        (f ((u + (N - (3 * d1) % N)) % N) * indInt B ((u + (N - (2 * d1) % N)) % N) * indInt C ((u + (N - d1)) % N)) *
        (f ((u + (N - (3 * z) % N)) % N) * indInt B ((u + (N - (2 * z) % N)) % N) * indInt C ((u + (N - z)) % N)))
      have hneg := sumInt_range_neg hN (fun w =>
        (f ((u + (N - (3 * d1) % N)) % N) * indInt B ((u + (N - (2 * d1) % N)) % N) * indInt C ((u + (N - d1)) % N)) *
        (f ((u + (N - (3 * ((w + d1) % N)) % N)) % N) *
         indInt B ((u + (N - (2 * ((w + d1) % N)) % N)) % N) *
         indInt C ((u + (N - (w + d1) % N)) % N)))
      rw [← hsh1, ← hneg]
      apply sumInt_congr; intro k hk
      have hkN : k < N := List.mem_range.mp hk
      let d2 := ((N - k % N) % N + d1) % N
      have hd2N : d2 < N := Nat.mod_lt _ hN
      have hd2_add : (d2 + k) % N = d1 := by
        dsimp only [d2]
        rw [Nat.mod_eq_of_lt hkN]
        by_cases hk0 : k = 0
        · subst hk0; simp [Nat.mod_eq_of_lt hd1N]
        · have hlt : N - k < N := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : N - k + d1 + k = d1 + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd1N]
      -- General helper: for any multiplier `c` (`1, 2, 3`), `(u + (N - (c*d2)%N))%N = ((u + (N - (c*d1)%N))%N + (c*k)%N)%N`!
      have hgen : ∀ c : Nat,
          (u + (N - (c * d2) % N)) % N = ((u + (N - (c * d1) % N)) % N + (c * k) % N) % N := by
        intro c
        rw [Nat.add_mod ((u + (N - (c * d1) % N)) % N), Nat.mod_mod, ← Nat.add_mod]
        have hc2lt : (c * d2) % N < N := Nat.mod_lt _ hN
        have hc1lt : (c * d1) % N < N := Nat.mod_lt _ hN
        have hcklt : (c * k) % N < N := Nat.mod_lt _ hN
        have hcd_eq : (c * d2 + c * k) % N = (c * d1) % N := by
          calc (c * d2 + c * k) % N
              = (c * (d2 + k)) % N := by rw [← Nat.mul_add]
            _ = ((c % N) * ((d2 + k) % N)) % N := Nat.mul_mod _ _ _
            _ = ((c % N) * d1) % N := by rw [hd2_add]
            _ = ((c % N) * (d1 % N)) % N := by rw [Nat.mod_eq_of_lt hd1N]
            _ = (c * d1) % N := (Nat.mul_mod _ _ _).symm
        have hadd1 : ((u + (N - (c * d2) % N)) % N + (c * d2) % N) % N = u % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u + (N - (c * d2) % N) + (c * d2) % N = u + N := by omega
          rw [this, Nat.add_mod_right]
        have hadd2 : ((u + (N - (c * d1) % N) + (c * k) % N) % N + (c * d2) % N) % N = u % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum_ck : ((c * k) % N + (c * d2) % N) % N = (c * d1) % N := by
            rw [← Nat.add_mod, Nat.add_comm, hcd_eq]
          have hstep : (u + (N - (c * d1) % N) + ((c * k) % N + (c * d2) % N)) % N =
                       (u + (N - (c * d1) % N) + (c * d1) % N) % N := by
            rw [Nat.add_mod (u + (N - (c * d1) % N)) ((c * k) % N + (c * d2) % N), hsum_ck,
                Nat.add_mod (u + (N - (c * d1) % N)) ((c * d1) % N), Nat.mod_eq_of_lt hc1lt]
          have : u + (N - (c * d1) % N) + (c * k) % N + (c * d2) % N =
                 u + (N - (c * d1) % N) + ((c * k) % N + (c * d2) % N) := by omega
          rw [this, hstep]
          have : u + (N - (c * d1) % N) + (c * d1) % N = u + N := by omega
          rw [this, Nat.add_mod_right]
        have hltA : (u + (N - (c * d2) % N)) % N < N := Nat.mod_lt _ hN
        have hltB : (u + (N - (c * d1) % N) + (c * k) % N) % N < N := Nat.mod_lt _ hN
        have hA : ((u + (N - (c * d2) % N)) % N + (c * d2) % N + (N - (c * d2) % N)) % N =
                  (u + (N - (c * d2) % N)) % N := by
          have : (u + (N - (c * d2) % N)) % N + (c * d2) % N + (N - (c * d2) % N) =
                 (u + (N - (c * d2) % N)) % N + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltA]
        have hB : ((u + (N - (c * d1) % N) + (c * k) % N) % N + (c * d2) % N + (N - (c * d2) % N)) % N =
                  (u + (N - (c * d1) % N) + (c * k) % N) % N := by
          have : (u + (N - (c * d1) % N) + (c * k) % N) % N + (c * d2) % N + (N - (c * d2) % N) =
                 (u + (N - (c * d1) % N) + (c * k) % N) % N + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltB]
        rw [← hA, ← hB, Nat.add_mod ((u + (N - (c * d2) % N)) % N + (c * d2) % N),
            Nat.add_mod ((u + (N - (c * d1) % N) + (c * k) % N) % N + (c * d2) % N), hadd1, hadd2]
      have h3 := hgen 3
      have h2 := hgen 2
      have h1 : (u + (N - d2)) % N = ((u + (N - d1)) % N + k) % N := by
        have hg := hgen 1
        simpa only [Nat.one_mul, Nat.mod_eq_of_lt hd2N, Nat.mod_eq_of_lt hd1N, Nat.mod_eq_of_lt hkN] using hg
      change (f ((u + (N - (3 * d1) % N)) % N) * indInt B ((u + (N - (2 * d1) % N)) % N) * indInt C ((u + (N - d1)) % N)) *
             (f ((u + (N - (3 * d2) % N)) % N) * indInt B ((u + (N - (2 * d2) % N)) % N) * indInt C ((u + (N - d2)) % N)) = _
      rw [h3, h2, h1, mulDeriv, indInt_fiberBool, indInt_fiberBool]
      simp [Int.mul_assoc, Int.mul_left_comm]
    rw [sumInt_congr _ _ _ (fun u _ => hexp u)]
    -- Swap `k` outermost, then reindex `u` by `x = (u + (N - (3*d1)%N)) % N`!
    rw [sumInt_swap]
    have hswap2 : sumInt (List.range N) (fun d1 =>
        sumInt (List.range N) (fun u => sumInt (List.range N) (fun k =>
          mulDeriv N f ((3 * k) % N) ((u + (N - (3 * d1) % N)) % N) *
          indInt (fiberBool N B ((2 * k) % N)) ((u + (N - (2 * d1) % N)) % N) *
          indInt (fiberBool N C k) ((u + (N - d1)) % N)))) =
        sumInt (List.range N) (fun k =>
        sumInt (List.range N) (fun d1 => sumInt (List.range N) (fun u =>
          mulDeriv N f ((3 * k) % N) ((u + (N - (3 * d1) % N)) % N) *
          indInt (fiberBool N B ((2 * k) % N)) ((u + (N - (2 * d1) % N)) % N) *
          indInt (fiberBool N C k) ((u + (N - d1)) % N)))) := by
      calc _ = sumInt (List.range N) (fun d1 =>
            sumInt (List.range N) (fun k => sumInt (List.range N) (fun u =>
              mulDeriv N f ((3 * k) % N) ((u + (N - (3 * d1) % N)) % N) *
              indInt (fiberBool N B ((2 * k) % N)) ((u + (N - (2 * d1) % N)) % N) *
              indInt (fiberBool N C k) ((u + (N - d1)) % N)))) := by
            apply sumInt_congr; intro d1 _; exact sumInt_swap _ _ _
        _ = _ := sumInt_swap _ _ _
    rw [hswap2]
    apply sumInt_congr; intro k _
    unfold ap3Form
    conv => rhs; rw [sumInt_swap]
    apply sumInt_congr; intro d1 hd1
    have hd1N : d1 < N := List.mem_range.mp hd1
    have hsh := sumInt_range_shift hN ((3 * d1) % N) (fun u =>
      mulDeriv N f ((3 * k) % N) ((u + (N - (3 * d1) % N)) % N) *
      indInt (fiberBool N B ((2 * k) % N)) ((u + (N - (2 * d1) % N)) % N) *
      indInt (fiberBool N C k) ((u + (N - d1)) % N))
    rw [← hsh]
    apply sumInt_congr; intro x hx
    have hxN : x < N := List.mem_range.mp hx
    have h3lt : (3 * d1) % N < N := Nat.mod_lt _ hN
    have h2lt : (2 * d1) % N < N := Nat.mod_lt _ hN
    have e0 : ((x + (3 * d1) % N) % N + (N - (3 * d1) % N)) % N = x := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : x + (3 * d1) % N + (N - (3 * d1) % N) = x + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hxN]
    have e1 : ((x + (3 * d1) % N) % N + (N - (2 * d1) % N)) % N = (x + d1) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdiv3 : 3 * d1 = N * (3 * d1 / N) + (3 * d1) % N := (Nat.div_add_mod (3 * d1) N).symm
      have hdiv2 : 2 * d1 = N * (2 * d1 / N) + (2 * d1) % N := (Nat.div_add_mod (2 * d1) N).symm
      have hadd1 : ((x + (3 * d1) % N + (N - (2 * d1) % N)) % N + (2 * d1) % N) % N = (x + 3 * d1) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + (3 * d1) % N + (N - (2 * d1) % N) + (2 * d1) % N = x + (3 * d1) % N + N := by omega
        rw [this, Nat.add_mod_right, Nat.add_mod x (3 * d1), Nat.add_mod x ((3 * d1) % N), Nat.mod_mod]
      have hadd2 : ((x + d1) % N + (2 * d1) % N) % N = (x + 3 * d1) % N := by
        rw [← Nat.add_mod]
        have : x + d1 + 2 * d1 = x + 3 * d1 := by omega
        rw [this]
      have hltA : (x + (3 * d1) % N + (N - (2 * d1) % N)) % N < N := Nat.mod_lt _ hN
      have hltB : (x + d1) % N < N := Nat.mod_lt _ hN
      have hA : ((x + (3 * d1) % N + (N - (2 * d1) % N)) % N + (2 * d1) % N + (N - (2 * d1) % N)) % N =
                (x + (3 * d1) % N + (N - (2 * d1) % N)) % N := by
        have : (x + (3 * d1) % N + (N - (2 * d1) % N)) % N + (2 * d1) % N + (N - (2 * d1) % N) =
               (x + (3 * d1) % N + (N - (2 * d1) % N)) % N + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltA]
      have hB : ((x + d1) % N + (2 * d1) % N + (N - (2 * d1) % N)) % N = (x + d1) % N := by
        have : (x + d1) % N + (2 * d1) % N + (N - (2 * d1) % N) = (x + d1) % N + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltB]
      rw [← hA, ← hB, Nat.add_mod ((x + (3 * d1) % N + (N - (2 * d1) % N)) % N + (2 * d1) % N),
          Nat.add_mod ((x + d1) % N + (2 * d1) % N), hadd1, hadd2]
    have e2 : ((x + (3 * d1) % N) % N + (N - d1)) % N = (x + 2 * d1) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd1 : ((x + (3 * d1) % N + (N - d1)) % N + d1) % N = (x + 3 * d1) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + (3 * d1) % N + (N - d1) + d1 = x + (3 * d1) % N + N := by omega
        rw [this, Nat.add_mod_right, Nat.add_mod x (3 * d1), Nat.add_mod x ((3 * d1) % N), Nat.mod_mod]
      have hadd2 : ((x + 2 * d1) % N + d1) % N = (x + 3 * d1) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + 2 * d1 + d1 = x + 3 * d1 := by omega
        rw [this]
      have hltA : (x + (3 * d1) % N + (N - d1)) % N < N := Nat.mod_lt _ hN
      have hltB : (x + 2 * d1) % N < N := Nat.mod_lt _ hN
      have hA : ((x + (3 * d1) % N + (N - d1)) % N + d1 + (N - d1)) % N =
                (x + (3 * d1) % N + (N - d1)) % N := by
        have : (x + (3 * d1) % N + (N - d1)) % N + d1 + (N - d1) =
               (x + (3 * d1) % N + (N - d1)) % N + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltA]
      have hB : ((x + 2 * d1) % N + d1 + (N - d1)) % N = (x + 2 * d1) % N := by
        have : (x + 2 * d1) % N + d1 + (N - d1) = (x + 2 * d1) % N + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hltB]
      rw [← hA, ← hB, Nat.add_mod ((x + (3 * d1) % N + (N - d1)) % N + d1),
          Nat.add_mod ((x + 2 * d1) % N + d1), hadd1, hadd2]
    rw [e0, e1, e2]
  rw [hsq_eq] at hcs
  exact hcs

/-- **HEADLINE THEOREM 2.3B (NEW Sharp Weighted-Fiber Spectral-Positivity-Free `U^{3,2r}` 4-AP Sifting Theorem):**
    For EVERY `N ≥ 1` with `gcd(2, N) = 1` and `gcd(3, N) = 1` (e.g., all `N` coprime to `6`),
    EVERY `r ≥ 1`, EVERY `f : Nat → Int`, and EVERY subsets `B, C, D ⊆ ℤ/Nℤ`:
      `|T₄(f, 1_B, 1_C, 1_D)|^{8r} ≤ |D|^{4r} · |B|^{2r} · |C|^{8r - 2} · ‖f‖_{U^{3,2r}}^{8r}`!
    Saves an exponential factor `(N / |C|)^{4r - 1}` over naive unweighted Jensen, completely
    eliminating the third-set density loss as `r = ⌈log(1/γ)⌉`, with ZERO Fourier analysis! -/
theorem u3r_4ap_sifting_sharp_all_r {N r : Nat}
    (hN : 0 < N) (hcop2 : Nat.gcd 2 N = 1) (hcop3 : Nat.gcd 3 N = 1) (hr : 1 ≤ r)
    (f : Nat → Int) (B C D : Nat → Bool) :
    (Int.natAbs (ap4Form N f (indInt B) (indInt C) (indInt D))) ^ (8 * r) ≤
    (cardBool N D) ^ (4 * r) * (cardBool N B) ^ (2 * r) *
    (cardBool N C) ^ (8 * r - 2) * u3rMoment N r f := by
  have h1 := ap4_cauchy_schwarz_to_ap3_fibers hN f B C D
  let a : Nat → Nat := fun k =>
    Int.natAbs (ap3Form N (mulDeriv N f ((3 * k) % N))
      (indInt (fiberBool N B ((2 * k) % N)))
      (indInt (fiberBool N C k)))
  have hnat2 : Int.natAbs (ap4Form N f (indInt B) (indInt C) (indInt D)) ^ 2 ≤
      cardBool N D * sumList (List.range N) a := by
    have habs : sumInt (List.range N) (fun k =>
        ap3Form N (mulDeriv N f ((3 * k) % N))
          (indInt (fiberBool N B ((2 * k) % N)))
          (indInt (fiberBool N C k))) ≤ (sumList (List.range N) a : Int) := by
      rw [← sumInt_ofNat]
      apply sumInt_le_sumInt; intro k _
      dsimp only [a]
      cases ap3Form N (mulDeriv N f ((3 * k) % N))
          (indInt (fiberBool N B ((2 * k) % N)))
          (indInt (fiberBool N C k)) <;> omega
    have hbound : (ap4Form N f (indInt B) (indInt C) (indInt D)) ^ 2 ≤
        ((cardBool N D * sumList (List.range N) a : Nat) : Int) := by
      rw [Int.natCast_mul]
      exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left habs (Int.natCast_nonneg _))
    rw [int_sq_eq_natAbs_sq] at hbound
    exact Int.ofNat_le.mp hbound
  -- Raise to power `4 * r`:
  have hpow := Nat.pow_le_pow_left hnat2 (4 * r)
  rw [← Nat.pow_mul, show 2 * (4 * r) = 8 * r by omega, Nat.mul_pow] at hpow
  -- Apply `nat_weighted_holder` at `m = 4 * r` with weights `w(k) = |C_k|` and
  -- `U(k) = |B|^{2r} * u2rMoment N r (Δ_{3k} f)`!
  let w : Nat → Nat := fun k => cardBool N (fiberBool N C k)
  let U : Nat → Nat := fun k => (cardBool N B) ^ (2 * r) * u2rMoment N r (mulDeriv N f ((3 * k) % N))
  have hpt : ∀ k ∈ List.range N, a k ^ (4 * r) ≤ w k ^ (4 * r - 1) * U k := by
    intro k _
    have hsift := leng_milicevic_u2r_3ap_sifting_all_r hN hcop2 hr
      (mulDeriv N f ((3 * k) % N)) (fiberBool N B ((2 * k) % N)) (fiberBool N C k)
    have hBk : cardBool N (fiberBool N B ((2 * k) % N)) ≤ cardBool N B :=
      cardBool_fiberBool_le N B ((2 * k) % N)
    calc a k ^ (4 * r)
        ≤ cardBool N (fiberBool N B ((2 * k) % N)) ^ (2 * r) * w k ^ (4 * r - 1) *
          u2rMoment N r (mulDeriv N f ((3 * k) % N)) := hsift
      _ ≤ (cardBool N B) ^ (2 * r) * w k ^ (4 * r - 1) *
          u2rMoment N r (mulDeriv N f ((3 * k) % N)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBk (2 * r)))
      _ = w k ^ (4 * r - 1) * U k := by
            dsimp only [U]; simp [Nat.mul_assoc, Nat.mul_left_comm]
  have hhold := nat_weighted_holder (List.range N) a w U (by omega) hpt
  have hsumW : sumList (List.range N) w = (cardBool N C) ^ 2 := sum_cardBool_fiberBool hN C
  -- Reindex `k ↦ (3 * k) % N` using `gcd(3, N) = 1` to match `u3rMoment N r f`!
  have hsumU : sumList (List.range N) U = (cardBool N B) ^ (2 * r) * u3rMoment N r f := by
    dsimp only [U]
    rw [sumList_mul_left]
    congr 1
    unfold u3rMoment
    have hcop := sumInt_range_mul_coprime hN hcop3 (fun k => (u2rMoment N r (mulDeriv N f k) : Int))
    rw [sumInt_ofNat, sumInt_ofNat] at hcop
    exact Int.ofNat.inj hcop
  rw [hsumW, hsumU] at hhold
  have hCexp : ((cardBool N C) ^ 2) ^ (4 * r - 1) = (cardBool N C) ^ (8 * r - 2) := by
    rw [← Nat.pow_mul]; congr 1; omega
  rw [hCexp] at hhold
  calc Int.natAbs (ap4Form N f (indInt B) (indInt C) (indInt D)) ^ (8 * r)
      ≤ (cardBool N D) ^ (4 * r) * (sumList (List.range N) a) ^ (4 * r) := hpow
    _ ≤ (cardBool N D) ^ (4 * r) * ((cardBool N C) ^ (8 * r - 2) * ((cardBool N B) ^ (2 * r) * u3rMoment N r f)) :=
          Nat.mul_le_mul_left _ hhold
    _ = (cardBool N D) ^ (4 * r) * (cardBool N B) ^ (2 * r) * (cardBool N C) ^ (8 * r - 2) * u3rMoment N r f := by
          simp [Nat.mul_assoc, Nat.mul_left_comm]

/-! ## Section 5: Yao Zhi (`arXiv:2612.25515`) Weighted Collisions, Double-Popular-Sum & Fractional Energy -/

/-- Exact additive representation count `r_{A+B}(s) = #{(a, b) ∈ A × B : (a + b) % N = s}`. -/
def sumRep (N : Nat) (A B : Nat → Bool) (s : Nat) : Nat :=
  sumList (List.range N) (fun a => if A a && B ((s + (N - a)) % N) then 1 else 0)

/-- Exact higher additive energy `E_m(A, B) = ∑_{s < N} r_{A+B}(s)^m` on `ℤ/Nℤ`. -/
def higherEnergy (N m : Nat) (A B : Nat → Bool) : Nat :=
  sumList (List.range N) (fun s => (sumRep N A B s) ^ m)

theorem sum_sumRep_eq_mul {N : Nat} (hN : 0 < N) (A B : Nat → Bool) :
    sumList (List.range N) (sumRep N A B) = cardBool N A * cardBool N B := by
  unfold sumRep cardBool
  rw [sumList_swap]
  have h1 : ∀ a ∈ List.range N,
      sumList (List.range N) (fun s => if A a && B ((s + (N - a)) % N) then 1 else 0) =
      indNat A a * sumList (List.range N) (indNat B) := by
    intro a ha
    have haN : a < N := List.mem_range.mp ha
    cases hAa : A a with
    | false =>
      have hz : sumList (List.range N) (fun s => if false && B ((s + (N - a)) % N) then 1 else 0) =
                sumList (List.range N) (fun _ => 0) :=
        sumList_congr _ _ _ (fun _ _ => rfl)
      rw [hz, sumList_zero]; simp [indNat, hAa]
    | true =>
      have hsh := sumInt_range_shift hN (N - a) (fun s => (indNat B s : Int))
      rw [sumInt_ofNat, sumInt_ofNat] at hsh
      have heq : sumList (List.range N) (fun s => if true && B ((s + (N - a)) % N) then 1 else 0) =
                 sumList (List.range N) (fun s => indNat B ((s + (N - a)) % N)) :=
        sumList_congr _ _ _ (fun s _ => by unfold indNat; cases B ((s + (N - a)) % N) <;> rfl)
      rw [heq, Int.ofNat.inj hsh]; simp [indNat, hAa]
  rw [sumList_congr _ _ _ h1, sumList_mul_right]

/-- **Theorem 2.4A (Yao Zhi Weighted-Collision Cauchy–Schwarz Inequality):**
    For EVERY collision weight `w : Nat → Nat` and EVERY sets `A, B ⊆ ℤ/Nℤ`:
      `(∑_s w(s) r_{A+B}(s))^2 ≤ (∑_s w(s)^2) · E₂(A, B)`. -/
theorem yao_zhi_weighted_collision_cs (N : Nat) (A B : Nat → Bool) (w : Nat → Nat) :
    (sumList (List.range N) (fun s => w s * sumRep N A B s)) ^ 2 ≤
    sumList (List.range N) (fun s => w s ^ 2) * higherEnergy N 2 A B :=
  cauchy_schwarz_nat (List.range N) w (sumRep N A B)

/-- **Theorem 2.4B (Exact Rational Fractional-Energy `E_{2+θ}` Log-Convexity):**
    For EVERY `N`, EVERY sets `A, B ⊆ ℤ/Nℤ`, EVERY integer orders `k₁ ≤ k ≤ k₂`, and EVERY
    rational interpolation weights `p, q ≥ 1` with `(p + q) * k = p * k₁ + q * k₂`:
      `E_k(A, B)^{p + q} ≤ E_{k₁}(A, B)^p · E_{k₂}(A, B)^q`!
    Provides exact rational continuous-exponent interpolation between Cauchy–Schwarz (`E₂`)
    and arbitrary higher moments (`E_k`) with ZERO real roots and ZERO floats! -/
theorem fractional_energy_log_convexity_all_rationals
    (N : Nat) (A B : Nat → Bool) {k1 k k2 p q : Nat}
    (h1 : k1 ≤ k) (h2 : k ≤ k2) (_hpq : 1 ≤ p + q)
    (hinterp : (p + q) * k = p * k1 + q * k2) :
    (higherEnergy N k A B) ^ (p + q) ≤
    (higherEnergy N k1 A B) ^ p * (higherEnergy N k2 A B) ^ q := by
  by_cases heq : k1 = k2
  · have hk1 : k = k1 := by omega
    have hk2 : k = k2 := by omega
    rw [← hk1, ← hk2, ← Nat.pow_add]
    exact Nat.le_refl _
  · have hdiff_pos : 0 < k2 - k1 := by omega
    have hlog := power_sum_general_log_convex (List.range N) (sumRep N A B) h1 h2
    -- Raise `hlog` to power `p + q` and match exponents via `p*(k - k1) = q*(k2 - k)`!
    have hbal1 : (k2 - k) * (p + q) = p * (k2 - k1) := by
      have h1' : p * k + q * k = p * k1 + q * k2 := by rw [← Nat.add_mul]; exact hinterp
      have h2' : (k2 - k) * p + (k2 - k) * q = p * (k2 - k1) := by
        have eA : (k2 - k) * p = p * k2 - p * k := by rw [Nat.mul_comm, Nat.mul_sub]
        have eB : (k2 - k) * q = q * k2 - q * k := by rw [Nat.mul_comm, Nat.mul_sub]
        have eC : p * (k2 - k1) = p * k2 - p * k1 := Nat.mul_sub p k2 k1
        have hpk : p * k ≤ p * k2 := Nat.mul_le_mul_left p h2
        have hqk : q * k ≤ q * k2 := Nat.mul_le_mul_left q h2
        have hpk1 : p * k1 ≤ p * k2 := Nat.mul_le_mul_left p (Nat.le_trans h1 h2)
        omega
      rw [Nat.mul_add]; exact h2'
    have hbal2 : (k - k1) * (p + q) = q * (k2 - k1) := by
      have h1' : p * k + q * k = p * k1 + q * k2 := by rw [← Nat.add_mul]; exact hinterp
      have h2' : (k - k1) * p + (k - k1) * q = q * (k2 - k1) := by
        have eA : (k - k1) * p = p * k - p * k1 := by rw [Nat.mul_comm, Nat.mul_sub]
        have eB : (k - k1) * q = q * k - q * k1 := by rw [Nat.mul_comm, Nat.mul_sub]
        have eC : q * (k2 - k1) = q * k2 - q * k1 := Nat.mul_sub q k2 k1
        have hpk : p * k1 ≤ p * k := Nat.mul_le_mul_left p h1
        have hqk : q * k1 ≤ q * k := Nat.mul_le_mul_left q h1
        have hqk2 : q * k1 ≤ q * k2 := Nat.mul_le_mul_left q (Nat.le_trans h1 h2)
        omega
      rw [Nat.mul_add]; exact h2'
    have hpow := Nat.pow_le_pow_left hlog (p + q)
    change ((higherEnergy N k A B) ^ (k2 - k1)) ^ (p + q) ≤
           ((higherEnergy N k1 A B) ^ (k2 - k) * (higherEnergy N k2 A B) ^ (k - k1)) ^ (p + q) at hpow
    have hLHS : ((higherEnergy N k A B) ^ (k2 - k1)) ^ (p + q) =
                ((higherEnergy N k A B) ^ (p + q)) ^ (k2 - k1) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    have hRHS : ((higherEnergy N k1 A B) ^ (k2 - k) * (higherEnergy N k2 A B) ^ (k - k1)) ^ (p + q) =
                ((higherEnergy N k1 A B) ^ p * (higherEnergy N k2 A B) ^ q) ^ (k2 - k1) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
          hbal1, hbal2]
    rw [hLHS, hRHS] at hpow
    exact nat_le_of_pow_le_pow hdiff_pos hpow

/-- **Theorem 2.4C (Double-Popular-Sum Core Truncation & Higher-Energy Amplification):**
    Given popularity threshold `τ`, let `P_τ = {s < N : τ ≤ r_{A+B}(s)}` be the popular sumset
    and `S = {s < N : 0 < r_{A+B}(s)}` be the support `A + B`. Then:
    (1) `|A| |B| ≤ ∑_{s ∈ P_τ} r_{A+B}(s) + τ · |A + B|`;
    (2) Whenever `2 * τ * |A + B| ≤ |A| |B|`, the popular sumset captures at least half the mass
        and satisfies `(|A| |B|)^m ≤ 2^m · |P_τ|^{m - 1} · E_m(A, B)` for EVERY `m ≥ 1`! -/
theorem double_popular_sum_core_truncation {N : Nat} (hN : 0 < N)
    (A B : Nat → Bool) (τ m : Nat) (hm : 1 ≤ m)
    (htau : 2 * τ * ((List.range N).filter (fun s => 0 < sumRep N A B s)).length ≤
            cardBool N A * cardBool N B) :
    (cardBool N A * cardBool N B) ^ m ≤
    2 ^ m * (((List.range N).filter (fun s => τ ≤ sumRep N A B s)).length) ^ (m - 1) *
    higherEnergy N m A B := by
  let P := (List.range N).filter (fun s => decide (τ ≤ sumRep N A B s))
  let Q := (List.range N).filter (fun s => !decide (τ ≤ sumRep N A B s))
  have hsplit : sumList P (sumRep N A B) + sumList Q (sumRep N A B) = cardBool N A * cardBool N B := by
    have h0 := sumList_filter_add_not (List.range N) (fun s => decide (τ ≤ sumRep N A B s)) (sumRep N A B)
    rw [sum_sumRep_eq_mul hN A B] at h0
    exact h0
  -- Bound tail `∑_{s ∈ Q} r(s) ≤ τ * |A + B|`!
  have htail : sumList Q (sumRep N A B) ≤
      τ * ((List.range N).filter (fun s => decide (0 < sumRep N A B s))).length := by
    have hq_le : sumList Q (sumRep N A B) ≤
        sumList (List.range N) (fun s => if 0 < sumRep N A B s then τ else 0) := by
      have h1 : sumList Q (sumRep N A B) ≤
          sumList Q (fun s => if 0 < sumRep N A B s then τ else 0) := by
        apply sumList_le_sumList; intro s hs
        have hmem := List.mem_filter.mp hs
        have hlt : ¬ (τ ≤ sumRep N A B s) := by
          have hb : decide (τ ≤ sumRep N A B s) = false := by simpa using hmem.2
          exact of_decide_eq_false hb
        by_cases hpos : 0 < sumRep N A B s
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn)]; omega
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hpos)]; omega
      have h2 : sumList P (fun s => if 0 < sumRep N A B s then τ else 0) +
                sumList Q (fun s => if 0 < sumRep N A B s then τ else 0) =
                sumList (List.range N) (fun s => if 0 < sumRep N A B s then τ else 0) :=
        sumList_filter_add_not (List.range N)
          (fun s => decide (τ ≤ sumRep N A B s))
          (fun s => if 0 < sumRep N A B s then τ else 0)
      omega
    have hcnt : sumList (List.range N) (fun s => if 0 < sumRep N A B s then τ else 0) =
        τ * ((List.range N).filter (fun s => decide (0 < sumRep N A B s))).length := by
      have haux : ∀ l : List Nat,
          sumList l (fun s => if 0 < sumRep N A B s then τ else 0) =
          τ * (l.filter (fun s => decide (0 < sumRep N A B s))).length := by
        intro l
        induction l with
        | nil => simp [sumList]
        | cons x t ih =>
          simp only [sumList_cons, List.filter_cons]
          by_cases hpos : 0 < sumRep N A B x
          · have hd : decide (0 < sumRep N A B x) = true := decide_eq_true hpos
            rw [ite_eq_left_iff.mpr (fun hn => absurd hpos hn), hd]
            simp only [↓reduceIte, List.length_cons, ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]
          · have hd : decide (0 < sumRep N A B x) = false := decide_eq_false hpos
            rw [ite_eq_right_iff.mpr (fun hp => absurd hp hpos), hd]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      exact haux (List.range N)
    omega
  have hmass : cardBool N A * cardBool N B ≤ 2 * sumList P (sumRep N A B) := by
    have h2tau : 2 * (τ * ((List.range N).filter (fun s => decide (0 < sumRep N A B s))).length) ≤
        cardBool N A * cardBool N B := by
      rw [← Nat.mul_assoc]; exact htau
    omega
  have hpow : (cardBool N A * cardBool N B) ^ m ≤ 2 ^ m * (sumList P (sumRep N A B)) ^ m := by
    calc (cardBool N A * cardBool N B) ^ m
        ≤ (2 * sumList P (sumRep N A B)) ^ m := Nat.pow_le_pow_left hmass m
      _ = 2 ^ m * (sumList P (sumRep N A B)) ^ m := Nat.mul_pow 2 _ m
  have hj := pow_sumList_le_length_mul_sumList_pow P (sumRep N A B) m hm
  have hPle : sumList P (fun s => sumRep N A B s ^ m) ≤ higherEnergy N m A B := by
    unfold higherEnergy
    have hsp : sumList P (fun s => sumRep N A B s ^ m) +
               sumList Q (fun s => sumRep N A B s ^ m) =
               sumList (List.range N) (fun s => sumRep N A B s ^ m) :=
      sumList_filter_add_not (List.range N)
        (fun s => decide (τ ≤ sumRep N A B s)) (fun s => sumRep N A B s ^ m)
    omega
  calc (cardBool N A * cardBool N B) ^ m
      ≤ 2 ^ m * (sumList P (sumRep N A B)) ^ m := hpow
    _ ≤ 2 ^ m * (P.length ^ (m - 1) * sumList P (fun s => sumRep N A B s ^ m)) :=
          Nat.mul_le_mul_left _ hj
    _ ≤ 2 ^ m * (P.length ^ (m - 1) * higherEnergy N m A B) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPle)
    _ = 2 ^ m * P.length ^ (m - 1) * higherEnergy N m A B := (Nat.mul_assoc _ _ _).symm

end MetaFrontier.KelleyMekaU2r
