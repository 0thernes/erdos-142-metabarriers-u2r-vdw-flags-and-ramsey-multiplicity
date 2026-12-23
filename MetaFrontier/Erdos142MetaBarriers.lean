/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Pillar 1 (NEW_THEOREM):
The Erdős #142 Natural Proof Meta-Barrier, Fekete-Product Exponent Blindness,
Fixed-Exponent Constant Oscillation, Unamortized Density-Increment Rank Wall,
and Constructive Discrete Fekete / Guerra–Toninelli Log-Scale Convergence Law.
-/

import MetaFrontier.ExactRat
import MetaFrontier.Core

namespace MetaFrontier.Erdos142MetaBarriers

open MetaFrontier

/-! ## Section 1: Exact `ceilLog2` Subadditivity on All Positive Integers -/

def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((m + 1) / 2)

def ceilLog2 (m : Nat) : Nat := ceilLog2Aux m m

theorem ceilLog2Aux_spec : ∀ fuel m : Nat, m ≤ fuel → m ≤ 2 ^ (ceilLog2Aux fuel m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this; simp [ceilLog2Aux]
  | succ fuel ih =>
    intro m hm
    unfold ceilLog2Aux
    by_cases h1 : m ≤ 1
    · simp only [h1, ↓reduceIte, Nat.pow_zero]
    · simp only [h1, ↓reduceIte]
      have hhalf : (m + 1) / 2 ≤ fuel := by omega
      have hih := ih ((m + 1) / 2) hhalf
      rw [Nat.pow_add, Nat.pow_one]
      omega

theorem le_two_pow_ceilLog2 (m : Nat) : m ≤ 2 ^ (ceilLog2 m) :=
  ceilLog2Aux_spec m m (Nat.le_refl m)

theorem ceilLog2Aux_le_of_le_pow : ∀ fuel m k : Nat, m ≤ 2 ^ k → ceilLog2Aux fuel m ≤ k := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; simp [ceilLog2Aux]
  | succ fuel ih =>
    intro m k hm
    unfold ceilLog2Aux
    by_cases h1 : m ≤ 1
    · simp only [h1, ↓reduceIte]; exact Nat.zero_le k
    · simp only [h1, ↓reduceIte]
      cases k with
      | zero => simp at hm; omega
      | succ k' =>
        have hhalf : (m + 1) / 2 ≤ 2 ^ k' := by
          rw [Nat.pow_succ] at hm; omega
        have hih := ih ((m + 1) / 2) k' hhalf
        omega

theorem ceilLog2_le_of_le_pow {m k : Nat} (h : m ≤ 2 ^ k) : ceilLog2 m ≤ k :=
  ceilLog2Aux_le_of_le_pow m m k h

theorem ceilLog2_mono {a b : Nat} (hab : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  ceilLog2_le_of_le_pow (Nat.le_trans hab (le_two_pow_ceilLog2 b))

theorem ceilLog2_mul_le (a b : Nat) : ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b := by
  apply ceilLog2_le_of_le_pow
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (le_two_pow_ceilLog2 a) (le_two_pow_ceilLog2 b)

theorem ceilLog2_two_pow (k : Nat) : ceilLog2 (2 ^ k) = k := by
  have hle : ceilLog2 (2 ^ k) ≤ k := ceilLog2_le_of_le_pow (Nat.le_refl _)
  have hge : k ≤ ceilLog2 (2 ^ k) := by
    by_cases h : k ≤ ceilLog2 (2 ^ k)
    · exact h
    · exfalso
      have hlt : ceilLog2 (2 ^ k) < k := by omega
      have hpow : 2 ^ (ceilLog2 (2 ^ k)) < 2 ^ k := Nat.pow_lt_pow_right (by omega) hlt
      have hspec := le_two_pow_ceilLog2 (2 ^ k)
      omega
  omega

/-! ## Section 2: General Piecewise-Linear Concave Chord Envelope Infrastructure -/

/-- A piecewise-linear chord sequence specified by strictly increasing breakpoints `T`
    and values `Y` starting at `T 0 = 1, Y 0 = 1`, with concave-secant condition
    `Y (m+1) * T m ≤ Y m * T (m+1)`. -/
structure ChordSpec where
  T : Nat → Nat
  Y : Nat → Nat
  T_zero : T 0 = 1
  Y_zero : Y 0 = 1
  T_strict_mono : ∀ m, T m < T (m + 1)
  Y_mono : ∀ m, Y m ≤ Y (m + 1)
  secant_antitone : ∀ m, Y (m + 1) * T m ≤ Y m * T (m + 1)

theorem ChordSpec.T_pos (S : ChordSpec) (m : Nat) : 0 < S.T m := by
  induction m with
  | zero => rw [S.T_zero]; omega
  | succ m ih => have := S.T_strict_mono m; omega

theorem ChordSpec.T_ge_succ (S : ChordSpec) (m : Nat) : m + 1 ≤ S.T m := by
  induction m with
  | zero => rw [S.T_zero]; exact Nat.le_refl 1
  | succ m ih => have := S.T_strict_mono m; omega

/-- Constructive segment lookup: returns `m` with `S.T m ≤ t < S.T (m + 1)` for all `t ≥ 1`. -/
def ChordSpec.segIdxAux (S : ChordSpec) (t : Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m =>
    if t < S.T (m + 1) then m else S.segIdxAux t fuel (m + 1)

def ChordSpec.segIdx (S : ChordSpec) (t : Nat) : Nat :=
  S.segIdxAux t t 0

theorem ChordSpec.segIdxAux_spec (S : ChordSpec) (t : Nat) :
    ∀ fuel m : Nat, S.T m ≤ t → t < S.T (m + fuel + 1) →
      S.T (S.segIdxAux t fuel m) ≤ t ∧ t < S.T (S.segIdxAux t fuel m + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hlo hhi
    simp only [segIdxAux]
    exact ⟨hlo, by simpa using hhi⟩
  | succ fuel ih =>
    intro m hlo hhi
    unfold segIdxAux
    by_cases hlt : t < S.T (m + 1)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]; exact ⟨hlo, hlt⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
      have hlo' : S.T (m + 1) ≤ t := by omega
      have hhi' : t < S.T (m + 1 + fuel + 1) := by
        have : m + 1 + fuel + 1 = m + (fuel + 1) + 1 := by omega
        rw [this]; exact hhi
      exact ih (m + 1) hlo' hhi'

theorem ChordSpec.segIdx_spec (S : ChordSpec) {t : Nat} (ht : 1 ≤ t) :
    S.T (S.segIdx t) ≤ t ∧ t < S.T (S.segIdx t + 1) := by
  apply S.segIdxAux_spec t t 0
  · rw [S.T_zero]; exact ht
  · have hge := S.T_ge_succ (0 + t + 1)
    omega

theorem ChordSpec.segIdx_eq_of_bounds (S : ChordSpec) {t m : Nat}
    (hlo : S.T m ≤ t) (hhi : t < S.T (m + 1)) : S.segIdx t = m := by
  have ht : 1 ≤ t := by have := S.T_pos m; omega
  obtain ⟨h1, h2⟩ := S.segIdx_spec ht
  have hmono : ∀ a b : Nat, a ≤ b → S.T a ≤ S.T b := by
    intro a b hab
    induction b with
    | zero => have : a = 0 := by omega
              subst this; exact Nat.le_refl _
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact Nat.le_refl _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (S.T_strict_mono b))
  by_cases hlt : S.segIdx t < m
  · have : S.T (S.segIdx t + 1) ≤ S.T m := hmono _ _ (by omega)
    omega
  · by_cases hgt : m < S.segIdx t
    · have : S.T (m + 1) ≤ S.T (S.segIdx t) := hmono _ _ (by omega)
      omega
    · omega

/-- Exact piecewise-linear chord evaluation in `QRat` on segment `m`. -/
def ChordSpec.evalSeg (S : ChordSpec) (m t : Nat) : QRat :=
  let dt := S.T (m + 1) - S.T m
  let dy := S.Y (m + 1) - S.Y m
  let num : Int := ((S.Y m * dt + (t - S.T m) * dy : Nat) : Int)
  QRat.mkPos num dt (by have := S.T_strict_mono m; omega)

/-- Global piecewise-linear deficiency function `Φ_S : Nat → QRat` (`Φ_S(0) = 0`). -/
def ChordSpec.eval (S : ChordSpec) (t : Nat) : QRat :=
  if t = 0 then 0 else S.evalSeg (S.segIdx t) t

theorem ChordSpec.eval_zero (S : ChordSpec) : S.eval 0 = 0 := rfl

theorem ChordSpec.eval_nonneg (S : ChordSpec) (t : Nat) : (0 : QRat) ≤ S.eval t := by
  unfold eval
  by_cases ht : t = 0
  · simp [ht]; exact QRat.le_refl 0
  · simp only [ht, ↓reduceIte, evalSeg, QRat.mkPos]
    rw [QRat.nonneg_iff]
    exact Int.natCast_nonneg _

theorem ChordSpec.eval_at_breakpoint (S : ChordSpec) (m : Nat) :
    S.eval (S.T m) ≈q QRat.ofNat (S.Y m) := by
  have hpos := S.T_pos m
  have hne : S.T m ≠ 0 := by omega
  have hseg : S.segIdx (S.T m) = m :=
    S.segIdx_eq_of_bounds (Nat.le_refl _) (S.T_strict_mono m)
  unfold eval
  simp only [hne, ↓reduceIte, hseg, evalSeg, QRat.mkPos, QRat.ofNat, QRat.eqv]
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Int.natCast_mul]
  change (S.Y m : Int) * ((S.T (m + 1) - S.T m : Nat) : Int) * 1 =
         (S.Y m : Int) * ((S.T (m + 1) - S.T m : Nat) : Int)
  exact Int.mul_one _

/-- Exact endpoint continuity: right endpoint of segment `m` matches `Y (m + 1)`. -/
theorem ChordSpec.evalSeg_right (S : ChordSpec) (m : Nat) :
    S.evalSeg m (S.T (m + 1)) ≈q QRat.ofNat (S.Y (m + 1)) := by
  unfold evalSeg QRat.mkPos QRat.ofNat QRat.eqv
  change ((S.Y m * (S.T (m + 1) - S.T m) + (S.T (m + 1) - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) * 1 =
         (S.Y (m + 1) : Int) * ((S.T (m + 1) - S.T m : Nat) : Int)
  rw [Int.mul_one]
  have hT := S.T_strict_mono m
  have hY := S.Y_mono m
  have hnat : S.Y m * (S.T (m + 1) - S.T m) + (S.T (m + 1) - S.T m) * (S.Y (m + 1) - S.Y m) =
      S.Y (m + 1) * (S.T (m + 1) - S.T m) := by
    rw [Nat.mul_comm (S.T (m + 1) - S.T m) (S.Y (m + 1) - S.Y m), ← Nat.add_mul]
    have : S.Y m + (S.Y (m + 1) - S.Y m) = S.Y (m + 1) := by omega
    rw [this]
  rw [hnat, Int.natCast_mul]

/-- Monotonicity: `Φ_S(t) ≤ Φ_S(t + 1)` for every `t : Nat`. -/
theorem ChordSpec.eval_mono_step (S : ChordSpec) (t : Nat) : S.eval t ≤ S.eval (t + 1) := by
  by_cases ht0 : t = 0
  · subst ht0; rw [S.eval_zero]; exact S.eval_nonneg 1
  · have ht1 : 1 ≤ t := by omega
    obtain ⟨hlo, hhi⟩ := S.segIdx_spec ht1
    generalize hm : S.segIdx t = m at hlo hhi
    by_cases hsame : t + 1 < S.T (m + 1)
    · have hseg1 : S.segIdx (t + 1) = m := S.segIdx_eq_of_bounds (by omega) hsame
      unfold eval
      have hne1 : t + 1 ≠ 0 := by omega
      simp only [ht0, hne1, ↓reduceIte, hm, hseg1]
      change S.evalSeg m t ≤ S.evalSeg m (t + 1)
      unfold evalSeg QRat.mkPos
      change ((S.Y m * (S.T (m + 1) - S.T m) + (t - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) *
             ((S.T (m + 1) - S.T m : Nat) : Int) ≤
             ((S.Y m * (S.T (m + 1) - S.T m) + (t + 1 - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) *
             ((S.T (m + 1) - S.T m : Nat) : Int)
      apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
      apply Int.ofNat_le.mpr
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · have heq : t + 1 = S.T (m + 1) := by omega
      have h1 : S.eval t ≤ S.evalSeg m (S.T (m + 1)) := by
        unfold eval
        simp only [ht0, ↓reduceIte, hm]
        change S.evalSeg m t ≤ S.evalSeg m (S.T (m + 1))
        unfold evalSeg QRat.mkPos
        change ((S.Y m * (S.T (m + 1) - S.T m) + (t - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) *
               ((S.T (m + 1) - S.T m : Nat) : Int) ≤
               ((S.Y m * (S.T (m + 1) - S.T m) + (S.T (m + 1) - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) *
               ((S.T (m + 1) - S.T m : Nat) : Int)
        apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
        apply Int.ofNat_le.mpr
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      have h2 : S.evalSeg m (S.T (m + 1)) ≤ S.eval (t + 1) := by
        have hr := S.evalSeg_right m
        have hl := S.eval_at_breakpoint (m + 1)
        rw [heq]
        have heqv := QRat.eqv_trans hr (QRat.eqv_symm hl)
        exact Int.le_of_eq heqv
      exact QRat.le_trans h1 h2

theorem ChordSpec.eval_mono (S : ChordSpec) {a b : Nat} (hab : a ≤ b) : S.eval a ≤ S.eval b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact QRat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact QRat.le_refl _
    · exact QRat.le_trans (ih (by omega)) (S.eval_mono_step b)

/-- Concave-secant average slope antitonicity: for EVERY `1 ≤ t`,
    `Φ_S(t + 1) * t ≤ Φ_S(t) * (t + 1)` (i.e., `Φ_S(t)/t` is non-increasing!). -/
theorem ChordSpec.avg_slope_step (S : ChordSpec) {t : Nat} (ht : 1 ≤ t) :
    S.eval (t + 1) * QRat.ofNat t ≤ S.eval t * QRat.ofNat (t + 1) := by
  obtain ⟨hlo, hhi⟩ := S.segIdx_spec ht
  generalize hm : S.segIdx t = m at hlo hhi
  have hT := S.T_strict_mono m
  have hY := S.Y_mono m
  have hsec := S.secant_antitone m
  have hne : t ≠ 0 := by omega
  have hne1 : t + 1 ≠ 0 := by omega
  have hseg_ineq : ∀ u : Nat, S.T m ≤ u → u < S.T (m + 1) →
      S.evalSeg m (u + 1) * QRat.ofNat u ≤ S.evalSeg m u * QRat.ofNat (u + 1) := by
    intro u hu1 hu2
    unfold evalSeg QRat.mkPos QRat.ofNat
    change (((S.Y m * (S.T (m + 1) - S.T m) + (u + 1 - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) * (u : Int)) *
           (((S.T (m + 1) - S.T m) * 1 : Nat) : Int) ≤
           (((S.Y m * (S.T (m + 1) - S.T m) + (u - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) * ((u + 1 : Nat) : Int)) *
           (((S.T (m + 1) - S.T m) * 1 : Nat) : Int)
    apply Int.mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    apply Int.ofNat_le.mpr
    have hu_sub : u + 1 - S.T m = (u - S.T m) + 1 := by omega
    rw [hu_sub]
    have hkey : S.T m * (S.Y (m + 1) - S.Y m) ≤ S.Y m * (S.T (m + 1) - S.T m) := by
      have h1 : S.T m * (S.Y (m + 1) - S.Y m) + S.T m * S.Y m = S.T m * S.Y (m + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : S.Y m * (S.T (m + 1) - S.T m) + S.Y m * S.T m = S.Y m * S.T (m + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h3 : S.T m * S.Y m = S.Y m * S.T m := Nat.mul_comm _ _
      have h4 : S.T m * S.Y (m + 1) = S.Y (m + 1) * S.T m := Nat.mul_comm _ _
      omega
    have hLHS : (S.Y m * (S.T (m + 1) - S.T m) + ((u - S.T m) + 1) * (S.Y (m + 1) - S.Y m)) * u =
        (S.Y m * (S.T (m + 1) - S.T m) + (u - S.T m) * (S.Y (m + 1) - S.Y m)) * u +
        u * (S.Y (m + 1) - S.Y m) := by
      have h1 : ((u - S.T m) + 1) * (S.Y (m + 1) - S.Y m) =
                (u - S.T m) * (S.Y (m + 1) - S.Y m) + (S.Y (m + 1) - S.Y m) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, ← Nat.add_assoc, Nat.add_mul, Nat.mul_comm (S.Y (m + 1) - S.Y m) u]
    have hRHS : (S.Y m * (S.T (m + 1) - S.T m) + (u - S.T m) * (S.Y (m + 1) - S.Y m)) * (u + 1) =
        (S.Y m * (S.T (m + 1) - S.T m) + (u - S.T m) * (S.Y (m + 1) - S.Y m)) * u +
        S.Y m * (S.T (m + 1) - S.T m) + (u - S.T m) * (S.Y (m + 1) - S.Y m) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have hu_split : u * (S.Y (m + 1) - S.Y m) =
        S.T m * (S.Y (m + 1) - S.Y m) + (u - S.T m) * (S.Y (m + 1) - S.Y m) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hmain := hseg_ineq t hlo hhi
  by_cases hsame : t + 1 < S.T (m + 1)
  · have hseg1 : S.segIdx (t + 1) = m := S.segIdx_eq_of_bounds (by omega) hsame
    unfold eval
    simp only [hne, hne1, ↓reduceIte, hm, hseg1]
    exact hmain
  · have heq : t + 1 = S.T (m + 1) := by omega
    have heqv1 : S.eval (t + 1) ≈q S.evalSeg m (t + 1) := by
      rw [heq]
      exact QRat.eqv_trans (S.eval_at_breakpoint (m + 1)) (QRat.eqv_symm (S.evalSeg_right m))
    have hmul_le : S.eval (t + 1) * QRat.ofNat t ≤ S.evalSeg m (t + 1) * QRat.ofNat t := by
      apply QRat.mul_le_mul_of_nonneg_right
      · rw [QRat.nonneg_iff]; exact Int.natCast_nonneg _
      · exact Int.le_of_eq heqv1
    have ht_eq : S.eval t = S.evalSeg m t := by unfold eval; simp [hne, hm]
    rw [ht_eq]
    exact QRat.le_trans hmul_le hmain

theorem ChordSpec.avg_slope_antitone (S : ChordSpec) {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    S.eval b * QRat.ofNat a ≤ S.eval a * QRat.ofNat b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact QRat.le_refl _
    · have hab' : a ≤ b := by omega
      have hb1 : 1 ≤ b := by omega
      have hih := ih hab'
      have hstep := S.avg_slope_step hb1
      -- Combine: eval(b+1) * b ≤ eval(b) * (b+1) and eval(b) * a ≤ eval(a) * b
      -- Multiply first by a > 0, second by (b+1) > 0, cancel b > 0!
      have h1 : (S.eval (b + 1) * QRat.ofNat b) * QRat.ofNat a ≤
                (S.eval b * QRat.ofNat (b + 1)) * QRat.ofNat a :=
        QRat.mul_le_mul_of_nonneg_right (by rw [QRat.nonneg_iff]; exact Int.natCast_nonneg _) hstep
      have h2 : (S.eval b * QRat.ofNat a) * QRat.ofNat (b + 1) ≤
                (S.eval a * QRat.ofNat b) * QRat.ofNat (b + 1) :=
        QRat.mul_le_mul_of_nonneg_right (by rw [QRat.nonneg_iff]; exact Int.natCast_nonneg _) hih
      -- Compare cross-multiplied numerators directly
      change (S.eval (b + 1)).num * (a : Int) * (((S.eval a).den * 1 : Nat) : Int) ≤
             (S.eval a).num * ((b + 1 : Nat) : Int) * (((S.eval (b + 1)).den * 1 : Nat) : Int)
      have h1' : (S.eval (b + 1)).num * (b : Int) * (a : Int) * ((S.eval b).den : Int) ≤
                 (S.eval b).num * ((b + 1 : Nat) : Int) * (a : Int) * ((S.eval (b + 1)).den : Int) := by
        change ((S.eval (b + 1)).num * (b : Int) * (a : Int)) * (((S.eval b).den * 1 * 1 : Nat) : Int) ≤
               ((S.eval b).num * ((b + 1 : Nat) : Int) * (a : Int)) * (((S.eval (b + 1)).den * 1 * 1 : Nat) : Int) at h1
        simpa [Nat.mul_one] using h1
      have h2' : (S.eval b).num * (a : Int) * ((b + 1 : Nat) : Int) * ((S.eval a).den : Int) ≤
                 (S.eval a).num * (b : Int) * ((b + 1 : Nat) : Int) * ((S.eval b).den : Int) := by
        change ((S.eval b).num * (a : Int) * ((b + 1 : Nat) : Int)) * (((S.eval a).den * 1 * 1 : Nat) : Int) ≤
               ((S.eval a).num * (b : Int) * ((b + 1 : Nat) : Int)) * (((S.eval b).den * 1 * 1 : Nat) : Int) at h2
        simpa [Nat.mul_one] using h2
      have hda := QRat.den_int_pos (S.eval a)
      have hdb := QRat.den_int_pos (S.eval b)
      have hdb1 := QRat.den_int_pos (S.eval (b + 1))
      have hb_pos : (0 : Int) < (b : Int) := by omega
      have m1 := Int.mul_le_mul_of_nonneg_right h1' (by omega : (0 : Int) ≤ ((S.eval a).den : Int))
      have m2 := Int.mul_le_mul_of_nonneg_right h2' (by omega : (0 : Int) ≤ ((S.eval (b + 1)).den : Int))
      have heqM : (S.eval b).num * ((b + 1 : Nat) : Int) * (a : Int) *
                  ((S.eval (b + 1)).den : Int) * ((S.eval a).den : Int) =
                  (S.eval b).num * (a : Int) * ((b + 1 : Nat) : Int) *
                  ((S.eval a).den : Int) * ((S.eval (b + 1)).den : Int) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hchain := Int.le_trans m1 (by rw [heqM]; exact m2)
      have hcancel : (S.eval (b + 1)).num * (a : Int) * ((S.eval a).den : Int) *
                     ((b : Int) * ((S.eval b).den : Int)) ≤
                     (S.eval a).num * ((b + 1 : Nat) : Int) * ((S.eval (b + 1)).den : Int) *
                     ((b : Int) * ((S.eval b).den : Int)) := by
        have eL : (S.eval (b + 1)).num * (b : Int) * (a : Int) *
                  ((S.eval b).den : Int) * ((S.eval a).den : Int) =
                  (S.eval (b + 1)).num * (a : Int) * ((S.eval a).den : Int) *
                  ((b : Int) * ((S.eval b).den : Int)) := by
          simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have eR : (S.eval a).num * (b : Int) * ((b + 1 : Nat) : Int) *
                  ((S.eval b).den : Int) * ((S.eval (b + 1)).den : Int) =
                  (S.eval a).num * ((b + 1 : Nat) : Int) * ((S.eval (b + 1)).den : Int) *
                  ((b : Int) * ((S.eval b).den : Int)) := by
          simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [← eL, ← eR]; exact hchain
      have hfin := Int.le_of_mul_le_mul_right hcancel (Int.mul_pos hb_pos hdb)
      simpa [Nat.mul_one] using hfin

/-- Universal Concave-Secant Subadditivity Theorem: EVERY `ChordSpec` is subadditive
    `Φ_S(s + t) ≤ Φ_S(s) + Φ_S(t)` for ALL `s, t : Nat`! -/
theorem ChordSpec.eval_subadditive (S : ChordSpec) (s t : Nat) :
    S.eval (s + t) ≤ S.eval s + S.eval t := by
  by_cases hs : s = 0
  · subst hs; rw [Nat.zero_add, S.eval_zero]
    change (S.eval t).num * ((1 * (S.eval t).den : Nat) : Int) ≤
           (0 * ((S.eval t).den : Int) + (S.eval t).num * 1) * ((S.eval t).den : Int)
    simp
  · by_cases ht : t = 0
    · subst ht; rw [Nat.add_zero, S.eval_zero]
      change (S.eval s).num * (((S.eval s).den * 1 : Nat) : Int) ≤
             ((S.eval s).num * 1 + 0 * ((S.eval s).den : Int)) * ((S.eval s).den : Int)
      simp
    · have hs1 : 1 ≤ s := by omega
      have ht1 : 1 ≤ t := by omega
      have h1 := S.avg_slope_antitone hs1 (by omega : s ≤ s + t)
      have h2 := S.avg_slope_antitone ht1 (by omega : t ≤ s + t)
      -- Add h1 and h2: Φ(s+t)*s + Φ(s+t)*t ≤ Φ(s)*(s+t) + Φ(t)*(s+t), cancel (s+t) > 0!
      have hsum := QRat.add_le_add h1 h2
      change (S.eval (s + t)).num * (((S.eval s).den * (S.eval t).den : Nat) : Int) ≤
             ((S.eval s).num * ((S.eval t).den : Int) + (S.eval t).num * ((S.eval s).den : Int)) *
             ((S.eval (s + t)).den : Int)
      have hst_pos : (0 : Int) < ((s + t : Nat) : Int) := by omega
      have h1' : (S.eval (s + t)).num * (s : Int) * ((S.eval s).den : Int) ≤
                 (S.eval s).num * ((s + t : Nat) : Int) * ((S.eval (s + t)).den : Int) := by
        change ((S.eval (s + t)).num * (s : Int)) * (((S.eval s).den * 1 : Nat) : Int) ≤
               ((S.eval s).num * ((s + t : Nat) : Int)) * (((S.eval (s + t)).den * 1 : Nat) : Int) at h1
        simpa [Nat.mul_one] using h1
      have h2' : (S.eval (s + t)).num * (t : Int) * ((S.eval t).den : Int) ≤
                 (S.eval t).num * ((s + t : Nat) : Int) * ((S.eval (s + t)).den : Int) := by
        change ((S.eval (s + t)).num * (t : Int)) * (((S.eval t).den * 1 : Nat) : Int) ≤
               ((S.eval t).num * ((s + t : Nat) : Int)) * (((S.eval (s + t)).den * 1 : Nat) : Int) at h2
        simpa [Nat.mul_one] using h2
      have hdt_nn : (0 : Int) ≤ ((S.eval t).den : Int) := Int.natCast_nonneg _
      have hds_nn : (0 : Int) ≤ ((S.eval s).den : Int) := Int.natCast_nonneg _
      have m1 := Int.mul_le_mul_of_nonneg_right h1' hdt_nn
      have m2 := Int.mul_le_mul_of_nonneg_right h2' hds_nn
      have hadd := Int.add_le_add m1 m2
      have hLHS : (S.eval (s + t)).num * (s : Int) * ((S.eval s).den : Int) * ((S.eval t).den : Int) +
                  (S.eval (s + t)).num * (t : Int) * ((S.eval t).den : Int) * ((S.eval s).den : Int) =
                  (S.eval (s + t)).num * (((S.eval s).den * (S.eval t).den : Nat) : Int) *
                  ((s + t : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_add]
        have e1 : (S.eval (s + t)).num * (s : Int) * ((S.eval s).den : Int) * ((S.eval t).den : Int) =
                  (S.eval (s + t)).num * (((S.eval s).den : Int) * ((S.eval t).den : Int)) * (s : Int) := by
          simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have e2 : (S.eval (s + t)).num * (t : Int) * ((S.eval t).den : Int) * ((S.eval s).den : Int) =
                  (S.eval (s + t)).num * (((S.eval s).den : Int) * ((S.eval t).den : Int)) * (t : Int) := by
          simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [e1, e2, ← Int.mul_add]
      have hRHS : (S.eval s).num * ((s + t : Nat) : Int) * ((S.eval (s + t)).den : Int) * ((S.eval t).den : Int) +
                  (S.eval t).num * ((s + t : Nat) : Int) * ((S.eval (s + t)).den : Int) * ((S.eval s).den : Int) =
                  ((S.eval s).num * ((S.eval t).den : Int) + (S.eval t).num * ((S.eval s).den : Int)) *
                  ((S.eval (s + t)).den : Int) * ((s + t : Nat) : Int) := by
        have e1 : (S.eval s).num * ((s + t : Nat) : Int) * ((S.eval (s + t)).den : Int) * ((S.eval t).den : Int) =
                  ((S.eval s).num * ((S.eval t).den : Int)) * ((S.eval (s + t)).den : Int) * ((s + t : Nat) : Int) := by
          simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have e2 : (S.eval t).num * ((s + t : Nat) : Int) * ((S.eval (s + t)).den : Int) * ((S.eval s).den : Int) =
                  ((S.eval t).num * ((S.eval s).den : Int)) * ((S.eval (s + t)).den : Int) * ((s + t : Nat) : Int) := by
          simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [e1, e2, ← Int.add_mul, ← Int.add_mul]
      rw [hLHS, hRHS] at hadd
      exact Int.le_of_mul_le_mul_right hadd hst_pos

/-- Exact factorization of `b² - a² = (b - a)(a + b)` in `Nat`. -/
theorem nat_sq_sub_sq {a b : Nat} (hab : a ≤ b) : b * b - a * a = (b - a) * (a + b) := by
  have h1 : b * b = a * a + (b - a) * (a + b) := by
    have hb : b = a + (b - a) := by omega
    have hL : b * b = (a + (b - a)) * (a + (b - a)) := by rw [← hb]
    have hR : (b - a) * (a + b) = (b - a) * (a + (a + (b - a))) := by rw [← hb]
    rw [hL, hR]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm (b - a) a]
    omega
  omega

/-- Exact chord numerator factorization: `a * ((b - a) * (a + b)) + (t - a * a) * (b - a) = (b - a) * (a * b + t)`. -/
theorem nat_chord_num_factor {a b t : Nat} (hab : a ≤ b) (ht : a * a ≤ t) :
    a * (b * b - a * a) + (t - a * a) * (b - a) = (b - a) * (a * b + t) := by
  rw [nat_sq_sub_sq hab]
  have h1 : a * ((b - a) * (a + b)) + (t - a * a) * (b - a) =
      (b - a) * (a * (a + b) + (t - a * a)) := by
    rw [Nat.mul_left_comm a (b - a) (a + b), Nat.mul_comm (t - a * a) (b - a), ← Nat.mul_add]
  rw [h1]
  congr 1
  rw [Nat.mul_add]
  omega

/-- Universal Square-Root Chord Ceiling: if `Y m ^ 2 = T m` for all `m`, then
    `Φ_S(t)^2 ≤ t` for EVERY `t : Nat`! (Exact 1-line algebraic chord identity!) -/
theorem ChordSpec.eval_sq_le (S : ChordSpec) (hsqrt : ∀ m, S.Y m * S.Y m = S.T m) (t : Nat) :
    S.eval t * S.eval t ≤ QRat.ofNat t := by
  by_cases ht0 : t = 0
  · subst ht0; rw [S.eval_zero]; decide
  · have ht1 : 1 ≤ t := by omega
    obtain ⟨hlo, hhi⟩ := S.segIdx_spec ht1
    generalize hm : S.segIdx t = m at hlo hhi
    have hY := S.Y_mono m
    have hTm := hsqrt m
    have hTm1 := hsqrt (m + 1)
    unfold eval
    simp only [ht0, ↓reduceIte, hm]
    change S.evalSeg m t * S.evalSeg m t ≤ QRat.ofNat t
    unfold evalSeg QRat.mkPos QRat.ofNat
    change (((S.Y m * (S.T (m + 1) - S.T m) + (t - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int) *
            ((S.Y m * (S.T (m + 1) - S.T m) + (t - S.T m) * (S.Y (m + 1) - S.Y m) : Nat) : Int)) * 1 ≤
           (t : Int) * (((S.T (m + 1) - S.T m) * (S.T (m + 1) - S.T m) : Nat) : Int)
    rw [Int.mul_one, ← Int.natCast_mul, ← Int.natCast_mul]
    apply Int.ofNat_le.mpr
    let a := S.Y m
    let b := S.Y (m + 1)
    let d := b - a
    have hdt : S.T (m + 1) - S.T m = d * (a + b) := by
      rw [← hTm1, ← hTm]; exact nat_sq_sub_sq hY
    have hnum : a * (S.T (m + 1) - S.T m) + (t - S.T m) * d = d * (a * b + t) := by
      rw [← hTm1, ← hTm]; exact nat_chord_num_factor hY (by rw [hTm]; exact hlo)
    change (a * (S.T (m + 1) - S.T m) + (t - S.T m) * d) *
           (a * (S.T (m + 1) - S.T m) + (t - S.T m) * d) ≤
           t * ((S.T (m + 1) - S.T m) * (S.T (m + 1) - S.T m))
    rw [hnum, hdt]
    have hcore : (a * b + t) * (a * b + t) ≤ t * ((a + b) * (a + b)) := by
      have haa : a * a ≤ t := by rw [hTm]; exact hlo
      have hbb : t ≤ b * b := by rw [hTm1]; omega
      have hprod : 0 ≤ ((t : Int) - (a * a : Int)) * ((b * b : Int) - (t : Int)) :=
        Int.mul_nonneg (by omega) (by omega)
      have hid : ((t : Int) * (((a : Int) + (b : Int)) * ((a : Int) + (b : Int)))) -
                 (((a : Int) * (b : Int) + (t : Int)) * ((a : Int) * (b : Int) + (t : Int))) =
                 ((t : Int) - (a : Int) * (a : Int)) * ((b : Int) * (b : Int) - (t : Int)) := by
        have e1 : ((a : Int) + (b : Int)) * ((a : Int) + (b : Int)) =
                  (a : Int) * (a : Int) + 2 * ((a : Int) * (b : Int)) + (b : Int) * (b : Int) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b : Int) (a : Int)]; omega
        have e2 : ((a : Int) * (b : Int) + (t : Int)) * ((a : Int) * (b : Int) + (t : Int)) =
                  ((a : Int) * (a : Int)) * ((b : Int) * (b : Int)) +
                  2 * ((t : Int) * ((a : Int) * (b : Int))) + (t : Int) * (t : Int) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have p1 : ((a : Int) * (b : Int)) * ((a : Int) * (b : Int)) =
                    ((a : Int) * (a : Int)) * ((b : Int) * (b : Int)) := by
            simp [Int.mul_assoc, Int.mul_left_comm]
          have p2 : ((a : Int) * (b : Int)) * (t : Int) = (t : Int) * ((a : Int) * (b : Int)) :=
            Int.mul_comm _ _
          rw [p1, p2]; omega
        rw [e1, e2, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have p3 : (t : Int) * (2 * ((a : Int) * (b : Int))) = 2 * ((t : Int) * ((a : Int) * (b : Int))) := by
          simp [Int.mul_left_comm]
        have p4 : (t : Int) * ((a : Int) * (a : Int)) = ((a : Int) * (a : Int)) * (t : Int) :=
          Int.mul_comm _ _
        rw [p3, p4]; omega
      have hcast : (((a * b + t) * (a * b + t) : Nat) : Int) ≤
                   ((t * ((a + b) * (a + b)) : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_add] at hprod hid ⊢
        omega
      exact Int.ofNat_le.mp hcast
    have eL : d * (a * b + t) * (d * (a * b + t)) = (d * d) * ((a * b + t) * (a * b + t)) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm]
    have eR : t * (d * (a + b) * (d * (a + b))) = (d * d) * (t * ((a + b) * (a + b))) := by
      simp [Nat.mul_assoc, Nat.mul_left_comm]
    rw [eL, eR]
    exact Nat.mul_le_mul_left (d * d) hcore

/-! ## Section 3: Theorem 1.1 — Fekete-Product Exponent-Oscillation Blindness `[1/6, 1/2]` -/

/-- Super-exponential base tower `u_0 = 2`, `u_{m+1} = u_m^5`, yielding breakpoints
    `T_0 = 1, T_1 = 4, T_{m+2} = u_m^6` and `Y_m = sqrt(T_m)`. -/
def oscU : Nat → Nat
  | 0 => 2
  | m + 1 => (oscU m) ^ 5

theorem oscU_ge_two (m : Nat) : 2 ≤ oscU m := by
  induction m with
  | zero => exact Nat.le_refl 2
  | succ m ih =>
    unfold oscU
    have h1 : 2 ^ 5 ≤ (oscU m) ^ 5 := Nat.pow_le_pow_left ih 5
    omega

def oscT : Nat → Nat
  | 0 => 1
  | 1 => 4
  | m + 2 => (oscU m) ^ 6

def oscY : Nat → Nat
  | 0 => 1
  | 1 => 2
  | m + 2 => (oscU m) ^ 3

theorem oscY_sq_eq_oscT (m : Nat) : oscY m * oscY m = oscT m := by
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [oscY, oscT, ← Nat.pow_add]

theorem oscY_strict_mono (m : Nat) : oscY m < oscY (m + 1) := by
  cases m with
  | zero => decide
  | succ m =>
    cases m with
    | zero => decide
    | succ m =>
      simp only [oscY, oscU]
      have hu := oscU_ge_two m
      have h1 : (oscU m) ^ 3 < (oscU m) ^ 15 := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : ((oscU m) ^ 5) ^ 3 = (oscU m) ^ 15 := (Nat.pow_mul (oscU m) 5 3).symm
      rw [h2]; exact h1

theorem oscT_strict_mono (m : Nat) : oscT m < oscT (m + 1) := by
  rw [← oscY_sq_eq_oscT m, ← oscY_sq_eq_oscT (m + 1)]
  have h := oscY_strict_mono m
  exact Nat.mul_lt_mul_of_lt_of_lt h h

theorem osc_secant_antitone (m : Nat) : oscY (m + 1) * oscT m ≤ oscY m * oscT (m + 1) := by
  rw [← oscY_sq_eq_oscT m, ← oscY_sq_eq_oscT (m + 1)]
  have h := Nat.le_of_lt (oscY_strict_mono m)
  have eL : oscY (m + 1) * (oscY m * oscY m) = (oscY m * oscY (m + 1)) * oscY m := by
    simp [Nat.mul_assoc, Nat.mul_comm]
  have eR : oscY m * (oscY (m + 1) * oscY (m + 1)) = (oscY m * oscY (m + 1)) * oscY (m + 1) := by
    simp [Nat.mul_assoc]
  rw [eL, eR]
  exact Nat.mul_le_mul_left _ h

def raghavanBehrendChord : ChordSpec where
  T := oscT
  Y := oscY
  T_zero := rfl
  Y_zero := rfl
  T_strict_mono := oscT_strict_mono
  Y_mono := fun m => Nat.le_of_lt (oscY_strict_mono m)
  secant_antitone := osc_secant_antitone

/-- The concrete oscillating log-deficiency `Φ(t)` living inside `[t^{1/6}, t^{1/2}]`. -/
def phiOsc (t : Nat) : QRat := raghavanBehrendChord.eval t

/-- Exact Raghavan floor: `t ≤ Φ(t)^6` for EVERY `t : Nat`! -/
theorem phiOsc_sixth_ge (t : Nat) : QRat.ofNat t ≤ (phiOsc t) ^ 6 := by
  by_cases ht0 : t = 0
  · subst ht0; unfold phiOsc; rw [raghavanBehrendChord.eval_zero]; decide
  · have ht1 : 1 ≤ t := by omega
    obtain ⟨hlo, hhi⟩ := raghavanBehrendChord.segIdx_spec ht1
    generalize hm : raghavanBehrendChord.segIdx t = m at hlo hhi
    unfold phiOsc ChordSpec.eval
    simp only [ht0, ↓reduceIte, hm]
    change QRat.ofNat t ≤ (raghavanBehrendChord.evalSeg m t) ^ 6
    have hnum_pow : ((raghavanBehrendChord.evalSeg m t) ^ 6).num =
        (raghavanBehrendChord.evalSeg m t).num ^ 6 := QRat.pow_num _ 6
    have hden_pow : ((raghavanBehrendChord.evalSeg m t) ^ 6).den =
        (raghavanBehrendChord.evalSeg m t).den ^ 6 := QRat.pow_den _ 6
    change (t : Int) * (((raghavanBehrendChord.evalSeg m t) ^ 6).den : Int) ≤
           ((raghavanBehrendChord.evalSeg m t) ^ 6).num * 1
    rw [hnum_pow, hden_pow, Int.mul_one]
    have hTm := oscY_sq_eq_oscT m
    have hTm1 := oscY_sq_eq_oscT (m + 1)
    have hY_le : oscY m ≤ oscY (m + 1) := Nat.le_of_lt (oscY_strict_mono m)
    have hdt : oscT (m + 1) - oscT m = (oscY (m + 1) - oscY m) * (oscY m + oscY (m + 1)) := by
      rw [← hTm1, ← hTm]; exact nat_sq_sub_sq hY_le
    have hnum : oscY m * (oscT (m + 1) - oscT m) + (t - oscT m) * (oscY (m + 1) - oscY m) =
        (oscY (m + 1) - oscY m) * (oscY m * oscY (m + 1) + t) := by
      rw [← hTm1, ← hTm]; exact nat_chord_num_factor hY_le (by rw [hTm]; exact hlo)
    change (t : Int) * (((oscT (m + 1) - oscT m) ^ 6 : Nat) : Int) ≤
           (((oscY m * (oscT (m + 1) - oscT m) + (t - oscT m) * (oscY (m + 1) - oscY m) : Nat) : Int)) ^ 6
    rw [← Int.natCast_pow, ← Int.natCast_mul]
    apply Int.ofNat_le.mpr
    rw [hnum, hdt, Nat.mul_pow, Nat.mul_pow, Nat.mul_left_comm]
    apply Nat.mul_le_mul_left ((oscY (m + 1) - oscY m) ^ 6)
    cases m with
    | zero =>
      have ht_small : t ≤ 3 := by change t < 4 at hhi; omega
      change t * (1 + 2) ^ 6 ≤ (1 * 2 + t) ^ 6
      have hlb : 3 ≤ 1 * 2 + t := by omega
      have hp : 3 ^ 6 ≤ (1 * 2 + t) ^ 6 := Nat.pow_le_pow_left hlb 6
      have h1 : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases h1 with rfl | rfl | rfl <;> decide
    | succ m' =>
      cases m' with
      | zero =>
        have hlo1 : 4 ≤ t := hlo
        have hhi1 : t < 64 := hhi
        change t * (2 + 8) ^ 6 ≤ (2 * 8 + t) ^ 6
        have h1 : 20 ≤ 2 * 8 + t := by omega
        have h2 : 20 ^ 6 ≤ (2 * 8 + t) ^ 6 := Nat.pow_le_pow_left h1 6
        have h3 : t * 10 ^ 6 ≤ 64 * 10 ^ 6 := Nat.mul_le_mul_right _ (by omega)
        omega
      | succ m'' =>
        let u := oscU m''
        have hu : 2 ≤ u := oscU_ge_two m''
        have ha_eq : oscY (m'' + 2) = u ^ 3 := rfl
        have hb_eq : oscY (m'' + 3) = u ^ 15 := by
          change (u ^ 5) ^ 3 = u ^ 15; rw [← Nat.pow_mul]
        rw [ha_eq, hb_eq]
        have hbinom : ∀ x y : Nat, 6 * x ^ 5 * y ≤ (x + y) ^ 6 := by
          intro x y
          have h2 : (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by
            have hsq : ∀ z : Nat, z ^ 2 = z * z := fun z => by rw [Nat.pow_succ, Nat.pow_one]
            rw [hsq, hsq, hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x]
            omega
          have h3 : (x + y) ^ 3 = (x + y) ^ 2 * (x + y) := Nat.pow_succ _ 2
          have h6 : (x + y) ^ 6 = ((x + y) ^ 3) ^ 2 := by rw [← Nat.pow_mul]
          have h3_lb : x ^ 3 + 3 * (x ^ 2 * y) ≤ (x + y) ^ 3 := by
            rw [h3, h2, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            have e1 : x ^ 2 * x = x ^ 3 := (Nat.pow_succ x 2).symm
            have e2 : 2 * (x * y) * x = 2 * (x ^ 2 * y) := by
              rw [Nat.pow_succ, Nat.pow_one]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            rw [e1, e2]; omega
          have h6_lb : (x ^ 3 + 3 * (x ^ 2 * y)) ^ 2 ≤ (x + y) ^ 6 := by
            rw [h6]; exact Nat.pow_le_pow_left h3_lb 2
          have hsq : 6 * x ^ 5 * y ≤ (x ^ 3 + 3 * (x ^ 2 * y)) ^ 2 := by
            rw [Nat.pow_succ (x ^ 3 + _), Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have e1 : x ^ 3 * (3 * (x ^ 2 * y)) = 3 * (x ^ 5 * y) := by
              have hx : x ^ 3 * x ^ 2 = x ^ 5 := (Nat.pow_add x 3 2).symm
              calc x ^ 3 * (3 * (x ^ 2 * y))
                  = 3 * ((x ^ 3 * x ^ 2) * y) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 3 * (x ^ 5 * y) := by rw [hx]
            have e2 : 3 * (x ^ 2 * y) * x ^ 3 = 3 * (x ^ 5 * y) := by
              rw [Nat.mul_comm (3 * (x ^ 2 * y)) (x ^ 3)]; exact e1
            have eL : 6 * x ^ 5 * y = 6 * (x ^ 5 * y) := Nat.mul_assoc _ _ _
            rw [e1, e2, eL]; omega
          exact Nat.le_trans hsq h6_lb
        have hab_eq : u ^ 3 * u ^ 15 = u ^ 18 := (Nat.pow_add u 3 15).symm
        rw [hab_eq]
        have hstep1 : 6 * u ^ 90 * t ≤ (u ^ 18 + t) ^ 6 := by
          have h := hbinom (u ^ 18) t
          have h90 : (u ^ 18) ^ 5 = u ^ 90 := (Nat.pow_mul u 18 5).symm
          rw [h90] at h; exact h
        have hu12 : 8 ≤ u ^ 12 := by
          have h := Nat.pow_le_pow_left hu 12; omega
        have h8u3 : 8 * u ^ 3 ≤ u ^ 15 := by
          calc 8 * u ^ 3 ≤ u ^ 12 * u ^ 3 := Nat.mul_le_mul_right _ hu12
            _ = u ^ 15 := (Nat.pow_add u 12 3).symm
        have hsum8 : 8 * (u ^ 3 + u ^ 15) ≤ 9 * u ^ 15 := by omega
        have hpow8 : 8 ^ 6 * (u ^ 3 + u ^ 15) ^ 6 ≤ 9 ^ 6 * u ^ 90 := by
          have h90 : (u ^ 15) ^ 6 = u ^ 90 := (Nat.pow_mul u 15 6).symm
          rw [← Nat.mul_pow, ← h90, ← Nat.mul_pow]
          exact Nat.pow_le_pow_left hsum8 6
        have hcoef : 9 ^ 6 ≤ 6 * 8 ^ 6 := by decide
        have hbound : (u ^ 3 + u ^ 15) ^ 6 ≤ 6 * u ^ 90 := by
          have h1 : 8 ^ 6 * (u ^ 3 + u ^ 15) ^ 6 ≤ 8 ^ 6 * (6 * u ^ 90) := by
            calc 8 ^ 6 * (u ^ 3 + u ^ 15) ^ 6
                ≤ 9 ^ 6 * u ^ 90 := hpow8
              _ ≤ (6 * 8 ^ 6) * u ^ 90 := Nat.mul_le_mul_right _ hcoef
              _ = 8 ^ 6 * (6 * u ^ 90) := by
                    have h : (6 * 8 ^ 6) * u ^ 90 = 8 ^ 6 * (6 * u ^ 90) := by
                      rw [Nat.mul_comm 6 (8 ^ 6), Nat.mul_assoc]
                    exact h
          exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 8 ^ 6)
        calc t * (u ^ 3 + u ^ 15) ^ 6
            ≤ t * (6 * u ^ 90) := Nat.mul_le_mul_left t hbound
          _ = 6 * u ^ 90 * t := Nat.mul_comm _ _
          _ ≤ (u ^ 18 + t) ^ 6 := hstep1

/-- Exact Behrend ceiling on EVERY tower breakpoint `T_{m+2} = u_m^6`: `Φ(T_{m+2})^2 = T_{m+2}`! -/
theorem phiOsc_hits_behrend_ceiling (m : Nat) :
    phiOsc (oscT (m + 2)) * phiOsc (oscT (m + 2)) ≈q QRat.ofNat (oscT (m + 2)) := by
  have heq := raghavanBehrendChord.eval_at_breakpoint (m + 2)
  change (phiOsc (oscT (m + 2))).num * 1 = ((oscY (m + 2) : Nat) : Int) * (phiOsc (oscT (m + 2))).den at heq
  rw [Int.mul_one] at heq
  unfold QRat.eqv QRat.ofNat
  change ((phiOsc (oscT (m + 2))).num * (phiOsc (oscT (m + 2))).num) * 1 =
         (oscT (m + 2) : Int) * (((phiOsc (oscT (m + 2))).den * (phiOsc (oscT (m + 2))).den : Nat) : Int)
  rw [Int.mul_one, heq, Int.natCast_mul]
  have hsq : (oscT (m + 2) : Int) = (oscY (m + 2) : Int) * (oscY (m + 2) : Int) := by
    rw [← oscY_sq_eq_oscT (m + 2), Int.natCast_mul]
  let D : Int := ((phiOsc (oscT (m + 2))).den : Int)
  change ((oscY (m + 2) : Int) * D) * ((oscY (m + 2) : Int) * D) = (oscT (m + 2) : Int) * (D * D)
  rw [hsq]; simp [Int.mul_assoc, Int.mul_left_comm]

/-- Exact Raghavan floor drop at EVERY midpoint `M_m = T_{m+2}^3 = u_m^{18}`:
    `Φ(M_m) < 2 * M_m^{1/6}` (i.e., `Φ(M_m)^6 < 64 * M_m`)! -/
theorem phiOsc_hits_raghavan_floor (m : Nat) :
    (phiOsc ((oscU m) ^ 18)) ^ 6 < QRat.ofNat (64 * (oscU m) ^ 18) := by
  let u := oscU m
  have hu : 2 ≤ u := oscU_ge_two m
  have hlo : oscT (m + 2) ≤ u ^ 18 := by
    change u ^ 6 ≤ u ^ 18; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hhi : u ^ 18 < oscT (m + 3) := by
    change u ^ 18 < (u ^ 5) ^ 6
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hseg : raghavanBehrendChord.segIdx (u ^ 18) = m + 2 :=
    raghavanBehrendChord.segIdx_eq_of_bounds hlo hhi
  have hne : u ^ 18 ≠ 0 := by have := Nat.pow_pos (by omega : 0 < u) (n := 18); omega
  change (phiOsc (u ^ 18)) ^ 6 < QRat.ofNat (64 * u ^ 18)
  unfold phiOsc ChordSpec.eval
  simp only [hne, ↓reduceIte, hseg]
  change (raghavanBehrendChord.evalSeg (m + 2) (u ^ 18)) ^ 6 < QRat.ofNat (64 * u ^ 18)
  have hnum_pow := QRat.pow_num (raghavanBehrendChord.evalSeg (m + 2) (u ^ 18)) 6
  have hden_pow := QRat.pow_den (raghavanBehrendChord.evalSeg (m + 2) (u ^ 18)) 6
  change ((raghavanBehrendChord.evalSeg (m + 2) (u ^ 18)) ^ 6).num * 1 <
         ((64 * u ^ 18 : Nat) : Int) * (((raghavanBehrendChord.evalSeg (m + 2) (u ^ 18)) ^ 6).den : Int)
  rw [hnum_pow, hden_pow, Int.mul_one]
  let a := u ^ 3
  let b := u ^ 15
  let d := b - a
  have ha_eq : oscY (m + 2) = a := rfl
  have hb_eq : oscY (m + 3) = b := by change (u ^ 5) ^ 3 = u ^ 15; rw [← Nat.pow_mul]
  have hTm : a * a = oscT (m + 2) := oscY_sq_eq_oscT (m + 2)
  have hTm1 : b * b = oscT (m + 3) := by rw [← hb_eq]; exact oscY_sq_eq_oscT (m + 3)
  have ha_lt_b : a < b := by rw [← ha_eq, ← hb_eq]; exact oscY_strict_mono (m + 2)
  have hd_pos : 0 < d := by omega
  have hdt : oscT (m + 3) - oscT (m + 2) = d * (a + b) := by
    rw [← hTm1, ← hTm]; exact nat_sq_sub_sq (Nat.le_of_lt ha_lt_b)
  have hnum : a * (oscT (m + 3) - oscT (m + 2)) + (u ^ 18 - oscT (m + 2)) * d = d * (2 * u ^ 18) := by
    have hf := nat_chord_num_factor (a := a) (b := b) (t := u ^ 18) (Nat.le_of_lt ha_lt_b) (by rw [hTm]; exact hlo)
    rw [hTm, hTm1] at hf
    have hab : a * b = u ^ 18 := (Nat.pow_add u 3 15).symm
    rw [hab] at hf
    have h2 : u ^ 18 + u ^ 18 = 2 * u ^ 18 := by omega
    rw [h2] at hf
    exact hf
  change (((oscY (m + 2) * (oscT (m + 3) - oscT (m + 2)) +
          (u ^ 18 - oscT (m + 2)) * (oscY (m + 3) - oscY (m + 2)) : Nat) : Int)) ^ 6 <
         ((64 * u ^ 18 : Nat) : Int) * (((oscT (m + 3) - oscT (m + 2)) ^ 6 : Nat) : Int)
  rw [← Int.natCast_pow, ← Int.natCast_mul]
  apply Int.ofNat_lt.mpr
  rw [ha_eq, hb_eq, hnum, hdt]
  have eL : (d * (2 * u ^ 18)) ^ 6 = d ^ 6 * (2 * u ^ 18) ^ 6 := Nat.mul_pow _ _ _
  have eR : 64 * u ^ 18 * (d * (a + b)) ^ 6 = d ^ 6 * (64 * u ^ 18 * (a + b) ^ 6) := by
    rw [Nat.mul_pow, Nat.mul_left_comm]
  rw [eL, eR]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos hd_pos)
  -- Need: (2 * u^18)^6 < 64 * u^18 * (u^3 + u^15)^6
  -- LHS = 64 * u^108 = 64 * u^18 * (u^15)^6 < 64 * u^18 * (u^3 + u^15)^6 since u^3 > 0!
  have hLHS : (2 * u ^ 18) ^ 6 = 64 * u ^ 18 * (u ^ 15) ^ 6 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
  rw [hLHS]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have hlt_base : u ^ 15 < u ^ 3 + u ^ 15 := by
    have : 0 < u ^ 3 := Nat.pow_pos (by omega); omega
  exact Nat.pow_lt_pow_left hlt_base (by decide)

/-- Lift `Φ` to all positive integers via `ceilLog2`: `Φ_int(N) = Φ(ceilLog2 N)` satisfies BOTH
    exact Fekete subadditivity on `r_Q(N) = N * δ(N)` AND exact product-deficiency subadditivity
    `Φ_int(M * N) ≤ Φ_int(M) + Φ_int(N)` for ALL `M, N ≥ 1`! -/
def phiInt (N : Nat) : QRat := phiOsc (ceilLog2 N)

theorem phiInt_mul_subadditive (M N : Nat) :
    phiInt (M * N) ≤ phiInt M + phiInt N := by
  unfold phiInt phiOsc
  exact QRat.le_trans
    (raghavanBehrendChord.eval_mono (ceilLog2_mul_le M N))
    (raghavanBehrendChord.eval_subadditive (ceilLog2 M) (ceilLog2 N))

/-- Universal Fekete Subadditivity from Monotone Non-Increasing Density `δ : Nat → QRat`:
    if `0 ≤ δ` is non-increasing, then `r(N) = N * δ(N)` satisfies `r(M + N) ≤ r(M) + r(N)`
    for ALL `M, N : Nat`! -/
theorem fekete_subadditive_of_antitone_density (δ : Nat → QRat)
    (hanti : ∀ a b, a ≤ b → δ b ≤ δ a) (M N : Nat) :
    QRat.ofNat (M + N) * δ (M + N) ≤ QRat.ofNat M * δ M + QRat.ofNat N * δ N := by
  have h1 : QRat.ofNat M * δ (M + N) ≤ QRat.ofNat M * δ M :=
    QRat.mul_le_mul_of_nonneg_left (by rw [QRat.nonneg_iff]; exact Int.natCast_nonneg _)
      (hanti M (M + N) (Nat.le_add_right M N))
  have h2 : QRat.ofNat N * δ (M + N) ≤ QRat.ofNat N * δ N :=
    QRat.mul_le_mul_of_nonneg_left (by rw [QRat.nonneg_iff]; exact Int.natCast_nonneg _)
      (hanti N (M + N) (Nat.le_add_left N M))
  have hsum := QRat.add_le_add h1 h2
  have hdist : QRat.ofNat (M + N) * δ (M + N) ≤
      QRat.ofNat M * δ (M + N) + QRat.ofNat N * δ (M + N) := by
    unfold QRat.ofNat
    change ((M + N : Nat) : Int) * (δ (M + N)).num * (((1 * (δ (M + N)).den) * (1 * (δ (M + N)).den) : Nat) : Int) ≤
           ((M : Int) * (δ (M + N)).num * ((1 * (δ (M + N)).den : Nat) : Int) +
            (N : Int) * (δ (M + N)).num * ((1 * (δ (M + N)).den : Nat) : Int)) *
           ((1 * (δ (M + N)).den : Nat) : Int)
    rw [Int.natCast_add, Int.add_mul, Int.natCast_mul]
    simp only [Nat.one_mul]
    have e1 : (((M : Int) * (δ (M + N)).num + (N : Int) * (δ (M + N)).num) *
              (((δ (M + N)).den : Int) * ((δ (M + N)).den : Int))) =
              ((M : Int) * (δ (M + N)).num * ((δ (M + N)).den : Int) +
               (N : Int) * (δ (M + N)).num * ((δ (M + N)).den : Int)) * ((δ (M + N)).den : Int) := by
      rw [Int.add_mul, Int.add_mul]
      simp [Int.mul_assoc]
    exact Int.le_of_eq e1
  exact QRat.le_trans hdist hsum

/-- **HEADLINE THEOREM 1.1 (Erdős #142 Fekete-Product Exponent-Oscillation Barrier):**
    There exists an explicit deficiency law `Φ : Nat → QRat` such that:
    (1) `Φ(0) = 0`, `Φ` is monotone non-decreasing, and `Φ(s + t) ≤ Φ(s) + Φ(t)` ∀ `s, t`
        (exact product supermultiplicativity on dyadic and general scales `ceilLog2`);
    (2) Every non-increasing density `δ(N)` driven by `Φ(ceilLog2 N)` yields exact Fekete
        subadditivity `r(M + N) ≤ r(M) + r(N)`;
    (3) `t ≤ Φ(t)^6` and `Φ(t)^2 ≤ t` for EVERY `t : Nat` (exact Raghavan–Behrend `[1/6, 1/2]` window);
    (4) Infinitely often `Φ(t)^2 = t` (Behrend ceiling `θ = 1/2`) AND infinitely often
        `Φ(t)^6 < 64 * t` (Raghavan floor `θ = 1/6`)! -/
theorem fekete_product_exponent_oscillation_barrier :
    (phiOsc 0 = 0) ∧
    (∀ a b, a ≤ b → phiOsc a ≤ phiOsc b) ∧
    (∀ s t, phiOsc (s + t) ≤ phiOsc s + phiOsc t) ∧
    (∀ M N, phiInt (M * N) ≤ phiInt M + phiInt N) ∧
    (∀ t, QRat.ofNat t ≤ (phiOsc t) ^ 6 ∧ phiOsc t * phiOsc t ≤ QRat.ofNat t) ∧
    (∀ m, ∃ t ≥ m, phiOsc t * phiOsc t ≈q QRat.ofNat t) ∧
    (∀ m, ∃ t ≥ m, (phiOsc t) ^ 6 < QRat.ofNat (64 * t)) := by
  refine ⟨rfl, fun _ _ h => raghavanBehrendChord.eval_mono h,
    fun s t => raghavanBehrendChord.eval_subadditive s t,
    phiInt_mul_subadditive,
    fun t => ⟨phiOsc_sixth_ge t, raghavanBehrendChord.eval_sq_le oscY_sq_eq_oscT t⟩,
    ?_, ?_⟩
  · intro m
    refine ⟨oscT (m + 2), ?_, phiOsc_hits_behrend_ceiling m⟩
    have hge : m + 2 + 1 ≤ oscT (m + 2) := raghavanBehrendChord.T_ge_succ (m + 2)
    omega
  · intro m
    refine ⟨(oscU m) ^ 18, ?_, phiOsc_hits_raghavan_floor m⟩
    have hge : m + 2 + 1 ≤ oscT (m + 2) := raghavanBehrendChord.T_ge_succ (m + 2)
    have hlo : oscT (m + 2) ≤ (oscU m) ^ 18 := by
      change (oscU m) ^ 6 ≤ (oscU m) ^ 18
      exact Nat.pow_le_pow_right (by have := oscU_ge_two m; omega) (by omega)
    omega

/-! ## Section 4: Theorem 1.2 — Fixed-Exponent `θ = 1/2` AM-GM Constant-Oscillation Barrier -/

def constT (m : Nat) : Nat := 16 ^ m
def constY (m : Nat) : Nat := 4 ^ m

theorem constY_sq_eq_constT (m : Nat) : constY m * constY m = constT m := by
  unfold constY constT
  rw [← Nat.mul_pow]

theorem constT_strict_mono (m : Nat) : constT m < constT (m + 1) := by
  unfold constT; rw [Nat.pow_succ]
  have hpos : 0 < 16 ^ m := Nat.pow_pos (by decide)
  omega

theorem constY_mono (m : Nat) : constY m ≤ constY (m + 1) := by
  unfold constY; rw [Nat.pow_succ]
  exact Nat.le_mul_of_pos_right _ (by decide)

theorem const_secant_antitone (m : Nat) : constY (m + 1) * constT m ≤ constY m * constT (m + 1) := by
  rw [← constY_sq_eq_constT m, ← constY_sq_eq_constT (m + 1)]
  have h := constY_mono m
  have eL : constY (m + 1) * (constY m * constY m) = (constY m * constY (m + 1)) * constY m := by
    simp [Nat.mul_assoc, Nat.mul_comm]
  have eR : constY m * (constY (m + 1) * constY (m + 1)) = (constY m * constY (m + 1)) * constY (m + 1) := by
    simp [Nat.mul_assoc]
  rw [eL, eR]; exact Nat.mul_le_mul_left _ h

def fixedExpChord : ChordSpec where
  T := constT
  Y := constY
  T_zero := rfl
  Y_zero := rfl
  T_strict_mono := constT_strict_mono
  Y_mono := constY_mono
  secant_antitone := const_secant_antitone

def psiConst (t : Nat) : QRat := fixedExpChord.eval t

/-- Exact AM-GM lower bound: `(4/5)^2 * t ≤ Ψ(t)^2` (i.e., `16 * t ≤ 25 * Ψ(t)^2`) for ALL `t`! -/
theorem psiConst_lower_amgm (t : Nat) :
    QRat.ofNat (16 * t) ≤ QRat.ofNat 25 * (psiConst t * psiConst t) := by
  by_cases ht0 : t = 0
  · subst ht0; unfold psiConst; rw [fixedExpChord.eval_zero]; decide
  · have ht1 : 1 ≤ t := by omega
    obtain ⟨hlo, hhi⟩ := fixedExpChord.segIdx_spec ht1
    generalize hm : fixedExpChord.segIdx t = m at hlo hhi
    unfold psiConst ChordSpec.eval
    simp only [ht0, ↓reduceIte, hm]
    change QRat.ofNat (16 * t) ≤ QRat.ofNat 25 * (fixedExpChord.evalSeg m t * fixedExpChord.evalSeg m t)
    let a := constY m
    have hb_eq : constY (m + 1) = 4 * a := by
      dsimp only [a, constY]; rw [Nat.pow_succ, Nat.mul_comm]
    have hTm : constT m = a * a := (constY_sq_eq_constT m).symm
    have hTm1 : constT (m + 1) = 16 * (a * a) := by
      rw [← constY_sq_eq_constT (m + 1), hb_eq]
      have : 4 * a * (4 * a) = 4 * (4 * (a * a)) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
      rw [this]; omega
    have hdt : constT (m + 1) - constT m = 15 * (a * a) := by omega
    have hdy : constY (m + 1) - constY m = 3 * a := by omega
    have hnum : a * (constT (m + 1) - constT m) + (t - constT m) * (constY (m + 1) - constY m) =
        3 * a * (4 * (a * a) + t) := by
      rw [hdt, hdy, hTm]
      have hle_aa : a * a ≤ t := by rw [← hTm]; exact hlo
      have h1 : a * (15 * (a * a)) = 3 * a * (5 * (a * a)) := by
        have eA : a * (15 * (a * a)) = 15 * (a * (a * a)) := Nat.mul_left_comm _ _ _
        have eB : 3 * a * (5 * (a * a)) = 3 * (5 * (a * (a * a))) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm]
        rw [eA, eB]; omega
      have h2 : (t - a * a) * (3 * a) = 3 * a * (t - a * a) := Nat.mul_comm _ _
      rw [h1, h2, ← Nat.mul_add]
      congr 1; omega
    unfold ChordSpec.evalSeg QRat.mkPos QRat.ofNat
    change ((16 * t : Nat) : Int) * ((1 * ((constT (m + 1) - constT m) * (constT (m + 1) - constT m)) : Nat) : Int) ≤
           ((25 : Nat) : Int) * ((((constY m * (constT (m + 1) - constT m) +
             (t - constT m) * (constY (m + 1) - constY m) : Nat) : Int)) *
            (((constY m * (constT (m + 1) - constT m) +
             (t - constT m) * (constY (m + 1) - constY m) : Nat) : Int))) * 1
    rw [Nat.one_mul, Int.mul_one, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
    apply Int.ofNat_le.mpr
    change 16 * t * ((constT (m + 1) - constT m) * (constT (m + 1) - constT m)) ≤
           25 * ((a * (constT (m + 1) - constT m) + (t - constT m) * (constY (m + 1) - constY m)) *
                 (a * (constT (m + 1) - constT m) + (t - constT m) * (constY (m + 1) - constY m)))
    rw [hnum, hdt]
    -- AM-GM: 16 * (a*a) * t ≤ (4*(a*a) + t)^2!
    have hamgm : 16 * (a * a) * t ≤ (4 * (a * a) + t) * (4 * (a * a) + t) := by
      have hsq : 0 ≤ ((4 * (a * a) : Int) - (t : Int)) * ((4 * (a * a) : Int) - (t : Int)) := by
        by_cases h : 0 ≤ (4 * (a * a) : Int) - (t : Int)
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have hid : (((4 * (a * a) + t) * (4 * (a * a) + t) : Nat) : Int) -
                 ((16 * (a * a) * t : Nat) : Int) =
                 ((4 * (a * a) : Int) - (t : Int)) * ((4 * (a * a) : Int) - (t : Int)) := by
        simp only [Int.natCast_mul, Int.natCast_add]
        change (4 * ((a : Int) * (a : Int)) + (t : Int)) * (4 * ((a : Int) * (a : Int)) + (t : Int)) -
               16 * ((a : Int) * (a : Int)) * (t : Int) =
               (4 * ((a : Int) * (a : Int)) - (t : Int)) * (4 * ((a : Int) * (a : Int)) - (t : Int))
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have p1 : (4 * ((a : Int) * (a : Int))) * (t : Int) = (t : Int) * (4 * ((a : Int) * (a : Int))) :=
          Int.mul_comm _ _
        have p2 : (4 * ((a : Int) * (a : Int))) * (t : Int) = 4 * (((a : Int) * (a : Int)) * (t : Int)) :=
          Int.mul_assoc _ _ _
        have p3 : (16 : Int) * ((a : Int) * (a : Int)) * (t : Int) =
                  16 * (((a : Int) * (a : Int)) * (t : Int)) := Int.mul_assoc _ _ _
        rw [← p1, p2, p3]; omega
      exact Int.ofNat_le.mp (by omega)
    have eL : 16 * t * (15 * (a * a) * (15 * (a * a))) =
              (225 * (a * a)) * (16 * (a * a) * t) := by
      have h1 : 16 * t * (15 * (a * a) * (15 * (a * a))) =
                15 * (15 * (16 * (a * (a * (a * (a * t)))))) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have h2 : (225 * (a * a)) * (16 * (a * a) * t) =
                225 * (16 * (a * (a * (a * (a * t))))) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm]
      rw [h1, h2]; omega
    have eR : 25 * (3 * a * (4 * (a * a) + t) * (3 * a * (4 * (a * a) + t))) =
              (225 * (a * a)) * ((4 * (a * a) + t) * (4 * (a * a) + t)) := by
      have h1 : 25 * (3 * a * (4 * (a * a) + t) * (3 * a * (4 * (a * a) + t))) =
                3 * (3 * (25 * (a * (a * ((4 * (a * a) + t) * (4 * (a * a) + t)))))) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm]
      have h2 : (225 * (a * a)) * ((4 * (a * a) + t) * (4 * (a * a) + t)) =
                225 * (a * (a * ((4 * (a * a) + t) * (4 * (a * a) + t)))) := by
        simp [Nat.mul_assoc]
      rw [h1, h2]; omega
    rw [eL, eR]
    exact Nat.mul_le_mul_left _ hamgm

/-- Exact midpoint drop at `M_m = 4 * 16^m`: `25 * Ψ(M_m)^2 = 16 * M_m` (constant `4/5`)! -/
theorem psiConst_midpoint_exact (m : Nat) :
    QRat.ofNat 25 * (psiConst (4 * 16 ^ m) * psiConst (4 * 16 ^ m)) ≈q
    QRat.ofNat (16 * (4 * 16 ^ m)) := by
  have hlo : constT m ≤ 4 * 16 ^ m := by
    unfold constT; exact Nat.le_mul_of_pos_left _ (by decide)
  have hhi : 4 * 16 ^ m < constT (m + 1) := by
    unfold constT; rw [Nat.pow_succ]
    have : 0 < 16 ^ m := Nat.pow_pos (by decide); omega
  have hseg : fixedExpChord.segIdx (4 * 16 ^ m) = m :=
    fixedExpChord.segIdx_eq_of_bounds hlo hhi
  have hne : 4 * 16 ^ m ≠ 0 := by have : 0 < 16 ^ m := Nat.pow_pos (by decide); omega
  unfold psiConst ChordSpec.eval
  simp only [hne, ↓reduceIte, hseg]
  let a := constY m
  have hb_eq : constY (m + 1) = 4 * a := by dsimp only [a, constY]; rw [Nat.pow_succ, Nat.mul_comm]
  have hTm : constT m = a * a := (constY_sq_eq_constT m).symm
  have hTm1 : constT (m + 1) = 16 * (a * a) := by
    rw [← constY_sq_eq_constT (m + 1), hb_eq]
    have : 4 * a * (4 * a) = 4 * (4 * (a * a)) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
    rw [this]; omega
  have hdt : constT (m + 1) - constT m = 15 * (a * a) := by omega
  have hdy : constY (m + 1) - constY m = 3 * a := by omega
  have h4T : 4 * 16 ^ m = 4 * (a * a) := by change 4 * constT m = _; rw [hTm]
  have hnum : a * (constT (m + 1) - constT m) + (4 * 16 ^ m - constT m) * (constY (m + 1) - constY m) =
      24 * (a * (a * a)) := by
    rw [hdt, hdy, h4T, hTm]
    have h1 : 4 * (a * a) - a * a = 3 * (a * a) := by omega
    rw [h1]
    have e1 : a * (15 * (a * a)) = 15 * (a * (a * a)) := Nat.mul_left_comm _ _ _
    have e2 : 3 * (a * a) * (3 * a) = 9 * (a * (a * a)) := by
      have : 3 * (a * a) * (3 * a) = 3 * (3 * (a * (a * a))) := by
        simp [Nat.mul_left_comm, Nat.mul_comm]
      rw [this]; omega
    rw [e1, e2, ← Nat.add_mul]
  unfold ChordSpec.evalSeg QRat.mkPos QRat.ofNat QRat.eqv
  change ((25 : Nat) : Int) * ((((constY m * (constT (m + 1) - constT m) +
           (4 * 16 ^ m - constT m) * (constY (m + 1) - constY m) : Nat) : Int)) *
          (((constY m * (constT (m + 1) - constT m) +
           (4 * 16 ^ m - constT m) * (constY (m + 1) - constY m) : Nat) : Int))) * 1 =
         ((16 * (4 * 16 ^ m) : Nat) : Int) *
         ((1 * ((constT (m + 1) - constT m) * (constT (m + 1) - constT m)) : Nat) : Int)
  rw [Nat.one_mul, Int.mul_one, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
  apply congrArg Int.ofNat
  change 25 * ((a * (constT (m + 1) - constT m) + (4 * 16 ^ m - constT m) * (constY (m + 1) - constY m)) *
               (a * (constT (m + 1) - constT m) + (4 * 16 ^ m - constT m) * (constY (m + 1) - constY m))) =
         16 * (4 * 16 ^ m) * ((constT (m + 1) - constT m) * (constT (m + 1) - constT m))
  rw [hnum, hdt, h4T]
  have eL : 25 * (24 * (a * (a * a)) * (24 * (a * (a * a)))) =
            24 * (24 * (25 * (a * (a * (a * (a * (a * a))))))) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm]
  have eR : 16 * (4 * (a * a)) * (15 * (a * a) * (15 * (a * a))) =
            4 * (15 * (15 * (16 * (a * (a * (a * (a * (a * a)))))))) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm]
  rw [eL, eR]; omega

/-- **HEADLINE THEOREM 1.2 (Fixed-Exponent Leading-Constant Oscillation Barrier):**
    Even when the deficiency exponent is locked identically at `θ = 1/2` (`(4/5)√t ≤ Ψ(t) ≤ √t`
    for ALL `t`), `Ψ` satisfies monotonicity, exact subadditivity, and exact product closure yet
    oscillates permanently between constant `1` (at `16^m`) and `4/5` (at `4 * 16^m`)! -/
theorem fixed_exponent_constant_oscillation_barrier :
    (psiConst 0 = 0) ∧
    (∀ a b, a ≤ b → psiConst a ≤ psiConst b) ∧
    (∀ s t, psiConst (s + t) ≤ psiConst s + psiConst t) ∧
    (∀ t, QRat.ofNat (16 * t) ≤ QRat.ofNat 25 * (psiConst t * psiConst t) ∧
          psiConst t * psiConst t ≤ QRat.ofNat t) ∧
    (∀ m, psiConst (16 ^ m) * psiConst (16 ^ m) ≈q QRat.ofNat (16 ^ m)) ∧
    (∀ m, QRat.ofNat 25 * (psiConst (4 * 16 ^ m) * psiConst (4 * 16 ^ m)) ≈q
          QRat.ofNat (16 * (4 * 16 ^ m))) := by
  refine ⟨rfl, fun _ _ h => fixedExpChord.eval_mono h,
    fun s t => fixedExpChord.eval_subadditive s t,
    fun t => ⟨psiConst_lower_amgm t, fixedExpChord.eval_sq_le constY_sq_eq_constT t⟩,
    ?_, psiConst_midpoint_exact⟩
  intro m
  have heq := fixedExpChord.eval_at_breakpoint m
  change (psiConst (16 ^ m)).num * 1 = ((4 ^ m : Nat) : Int) * (psiConst (16 ^ m)).den at heq
  rw [Int.mul_one] at heq
  unfold QRat.eqv QRat.ofNat
  change ((psiConst (16 ^ m)).num * (psiConst (16 ^ m)).num) * 1 =
         ((16 ^ m : Nat) : Int) * (((psiConst (16 ^ m)).den * (psiConst (16 ^ m)).den : Nat) : Int)
  rw [Int.mul_one, heq, Int.natCast_mul]
  have h16 : ((16 ^ m : Nat) : Int) = ((4 ^ m : Nat) : Int) * ((4 ^ m : Nat) : Int) := by
    have hnat : 16 ^ m = 4 ^ m * 4 ^ m := (constY_sq_eq_constT m).symm
    rw [hnat, Int.natCast_mul]
  let D : Int := ((psiConst (16 ^ m)).den : Int)
  change (((4 ^ m : Nat) : Int) * D) * (((4 ^ m : Nat) : Int) * D) = ((16 ^ m : Nat) : Int) * (D * D)
  rw [h16]; simp [Int.mul_assoc, Int.mul_left_comm]

/-! ## Section 5: Theorem 1.3 — Unamortized Density-Increment Rank Barrier & Amortized Equivalence -/

/-- Exact Faulhaber Power-Sum Lower Bound in `Nat`: for ALL `p, N : Nat`,
    `N ^ (p + 1) ≤ (p + 1) * ∑_{j < N} (j + 1)^p`. (Zero floats, zero `Classical.choice`!) -/
theorem faulhaber_power_sum_lower (p N : Nat) :
    N ^ (p + 1) ≤ (p + 1) * sumList (List.range N) (fun j => (j + 1) ^ p) := by
  induction N with
  | zero => simp [sumList]
  | succ N ih =>
    rw [List.range_succ, sumList_append, sumList_cons, sumList_nil]
    have hzero : (N + 1) ^ p + 0 = (N + 1) ^ p := Nat.add_zero _
    rw [hzero, Nat.mul_add]
    have hdiff : (N + 1) ^ (p + 1) ≤ N ^ (p + 1) + (p + 1) * (N + 1) ^ p := by
      -- telescoping: (N+1)^{p+1} - N^{p+1} = ∑_{i=0}^p (N+1)^i * N^{p-i} ≤ (p+1) * (N+1)^p!
      have htel : ∀ k : Nat, (N + 1) ^ k ≤ N ^ k + k * (N + 1) ^ (k - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          cases k with
          | zero => simp
          | succ k' =>
            have ihk' := ihk
            simp only [Nat.add_sub_cancel] at ihk' ⊢
            calc (N + 1) ^ (k' + 2)
                = (N + 1) ^ (k' + 1) * (N + 1) := Nat.pow_succ _ _
              _ = (N + 1) ^ (k' + 1) * N + (N + 1) ^ (k' + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ ≤ (N ^ (k' + 1) + (k' + 1) * (N + 1) ^ k') * N + (N + 1) ^ (k' + 1) :=
                    Nat.add_le_add_right (Nat.mul_le_mul_right N ihk') _
              _ = N ^ (k' + 2) + (k' + 1) * ((N + 1) ^ k' * N) + (N + 1) ^ (k' + 1) := by
                    rw [Nat.add_mul, ← Nat.pow_succ, Nat.mul_assoc]
              _ ≤ N ^ (k' + 2) + (k' + 1) * ((N + 1) ^ k' * (N + 1)) + (N + 1) ^ (k' + 1) := by
                    apply Nat.add_le_add_right
                    apply Nat.add_le_add_left
                    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
              _ = N ^ (k' + 2) + (k' + 2) * (N + 1) ^ (k' + 1) := by
                    rw [← Nat.pow_succ, Nat.add_assoc, Nat.add_mul (k' + 1) 1, Nat.one_mul]
      simpa only [Nat.add_sub_cancel] using htel (p + 1)
    omega

/-- **HEADLINE THEOREM 1.3A (Unamortized Density-Increment Rank Barrier — Razborov–Rudich for #142):**
    Any local density-increment recurrence starting at ambient log-scale `D₀` and density deficit
    `L₀ = log₂(1/α₀)` that executes `R` rounds `(D_j, L_j)` where:
    - Each round at most halves the deficit-drop by 1 (`L_{j+1} ≥ L_j - 1`, i.e., `α_{j+1} ≤ 2 α_j`),
    - Halts at `L_R = 0`,
    - Pays fresh unamortized rank `d_j ≥ c * L_j^a` and log-scale cost `D_j - D_{j+1} ≥ d_j * L_j^b`,
    MUST satisfy `c * L₀^{a+b+1} ≤ (a + b + 1) * D₀` — algebraically locking the exponent at
    `θ ≤ 1 / (a + b + 1)`! -/
theorem unamortized_density_increment_rank_barrier
    (R a b c : Nat) (D L d : Nat → Nat)
    (hstep : ∀ j < R, L j ≤ L (j + 1) + 1)
    (hhalt : L R = 0)
    (hrank : ∀ j < R, c * (L j) ^ a ≤ d j)
    (hcost : ∀ j < R, D (j + 1) + d j * (L j) ^ b ≤ D j) :
    c * (L 0) ^ (a + b + 1) ≤ (a + b + 1) * D 0 := by
  -- Step 1: By reverse induction, L(R - k) ≤ k, hence R ≥ L 0 and L(R - (j + 1)) ≥ ...
  -- Actually even simpler: for every m < L 0, there is a last round `j_m < R` where `L j_m ≥ m + 1`!
  -- Wait: simpler direct induction on `R` proves `∑_{j < R} d_j * (L j)^b ≤ D 0` AND
  -- `L j ≥ L 0 - j` for all `j ≤ R`!
  have hL_ge : ∀ j ≤ R, L 0 ≤ L j + j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      have hs := hstep j (by omega)
      omega
  have hR_ge : L 0 ≤ R := by
    have := hL_ge R (Nat.le_refl R); omega
  -- Telescope total budget: ∑_{j < R} d j * (L j)^b ≤ D 0
  have hbudget : ∀ k ≤ R, D k + sumList (List.range k) (fun j => d j * (L j) ^ b) ≤ D 0 := by
    intro k
    induction k with
    | zero => intro _; simp [sumList]
    | succ k ih =>
      intro hk
      rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
      have hih := ih (by omega)
      have hc := hcost k (by omega)
      omega
  have htot : sumList (List.range (L 0)) (fun j => d j * (L j) ^ b) ≤ D 0 := by
    have hsplit : List.range R = List.range (L 0) ++ (List.range (R - L 0)).map (fun i => L 0 + i) := by
      have haux : ∀ u v : Nat, List.range (u + v) = List.range u ++ (List.range v).map (fun i => u + i) := by
        intro u v
        induction v with
        | zero => simp
        | succ v ihv =>
          rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
              List.map_cons, List.map_nil, ihv, List.append_assoc]
      have hR : R = L 0 + (R - L 0) := by omega
      conv => lhs; rw [hR]
      exact haux (L 0) (R - L 0)
    have hR := hbudget R (Nat.le_refl R)
    rw [hsplit, sumList_append] at hR
    omega
  -- Lower bound each term j < L 0 using L j ≥ L 0 - j:
  have hlb : c * sumList (List.range (L 0)) (fun j => (L 0 - j) ^ (a + b)) ≤
      sumList (List.range (L 0)) (fun j => d j * (L j) ^ b) := by
    rw [← sumList_mul_left]
    apply sumList_le_sumList; intro j hj
    have hjlt : j < L 0 := List.mem_range.mp hj
    have hLj : L 0 - j ≤ L j := by have := hL_ge j (by omega); omega
    have hpow : (L 0 - j) ^ (a + b) ≤ (L j) ^ a * (L j) ^ b := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hLj a) (Nat.pow_le_pow_left hLj b)
    calc c * (L 0 - j) ^ (a + b)
        ≤ c * ((L j) ^ a * (L j) ^ b) := Nat.mul_le_mul_left c hpow
      _ = (c * (L j) ^ a) * (L j) ^ b := (Nat.mul_assoc _ _ _).symm
      _ ≤ d j * (L j) ^ b := Nat.mul_le_mul_right _ (hrank j (by omega))
  -- Reverse index bijection: ∑_{j < L 0} (L 0 - j)^{a+b} = ∑_{j < L 0} (j + 1)^{a+b}!
  have hrev : sumList (List.range (L 0)) (fun j => (j + 1) ^ (a + b)) =
      sumList (List.range (L 0)) (fun j => (L 0 - j) ^ (a + b)) := by
    let N := L 0
    let g : Nat → Nat := fun j => N - 1 - j
    have hg : ∀ j < N, g j < N := fun j hj => by dsimp only [g]; omega
    have hinv : ∀ j < N, g (g j) = j := fun j hj => by dsimp only [g]; omega
    have hbij := sumList_range_bij g g (fun j => (j + 1) ^ (a + b)) hg hg hinv hinv
    rw [← hbij]
    apply sumList_congr; intro j hj
    have hjlt : j < N := List.mem_range.mp hj
    have heq : g j + 1 = N - j := by dsimp only [g]; omega
    rw [heq]
  have hfaul := faulhaber_power_sum_lower (a + b) (L 0)
  rw [hrev] at hfaul
  calc c * (L 0) ^ (a + b + 1)
      ≤ c * ((a + b + 1) * sumList (List.range (L 0)) (fun j => (L 0 - j) ^ (a + b))) :=
          Nat.mul_le_mul_left c hfaul
    _ = (a + b + 1) * (c * sumList (List.range (L 0)) (fun j => (L 0 - j) ^ (a + b))) :=
          Nat.mul_left_comm _ _ _
    _ ≤ (a + b + 1) * sumList (List.range (L 0)) (fun j => d j * (L j) ^ b) :=
          Nat.mul_le_mul_left _ hlb
    _ ≤ (a + b + 1) * D 0 := Nat.mul_le_mul_left _ htot

/-- Concrete instantiation: Sanders-type `O(L^4)` per-round rank (`a=4, b=1`) is locked at `θ ≤ 1/6`! -/
theorem unamortized_sanders_rank_locked_at_sixth
    (R c : Nat) (D L d : Nat → Nat)
    (hstep : ∀ j < R, L j ≤ L (j + 1) + 1) (hhalt : L R = 0)
    (hrank : ∀ j < R, c * (L j) ^ 4 ≤ d j)
    (hcost : ∀ j < R, D (j + 1) + d j * L j ≤ D j) :
    c * (L 0) ^ 6 ≤ 6 * D 0 := by
  have h := unamortized_density_increment_rank_barrier R 4 1 c D L d hstep hhalt hrank
    (fun j hj => by simpa [Nat.pow_one] using hcost j hj)
  exact h

/-- **HEADLINE THEOREM 1.3B (Killer-B Additive-Increment Double-Log Collapse Barrier):**
    If each round shrinks the log-scale by a factor `B ≥ 2` (`B * D_{j+1} ≤ D_j`) and takes at least
    `R` rounds while ending at `D_R ≥ 1`, then `B ^ R ≤ D 0` — forcing `R ≤ log_B(D₀)`!
    When an additive `α + c α^{K+1}` increment forces `R ≥ 2^L` rounds, `L ≤ log₂ log_B N`! -/
theorem killer_b_multiplicative_scale_collapse
    (R B : Nat) (D : Nat → Nat)
    (hshrink : ∀ j < R, B * D (j + 1) ≤ D j)
    (hfinal : 1 ≤ D R) :
    B ^ R ≤ D 0 := by
  have haux : ∀ k ≤ R, B ^ k * D k ≤ D 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hs := hshrink k (by omega)
      calc B ^ (k + 1) * D (k + 1)
          = B ^ k * (B * D (k + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ B ^ k * D k := Nat.mul_le_mul_left _ hs
        _ ≤ D 0 := hih
  have hR := haux R (Nat.le_refl R)
  calc B ^ R = B ^ R * 1 := (Nat.mul_one _).symm
    _ ≤ B ^ R * D R := Nat.mul_le_mul_left _ hfinal
    _ ≤ D 0 := hR

/-- **HEADLINE THEOREM 1.3C (Amortized Global-Rank Threshold for Behrend's `θ = 1/2`):**
    If a density-increment loop reaches Behrend's exponent `θ = 1/2` (`D₀ ≤ C * L₀^2`) while
    every round pays linear-in-deficit ambient cost `D_j - D_{j+1} ≥ d_j * L_j` across the top
    half of the descent (`L_j ≥ L₀ / 2` for `j < m`), then the CUMULATIVE rank across those `m`
    rounds satisfies `(L₀ / 2) * ∑_{j < m} d_j ≤ C * L₀^2`, i.e., `∑ d_j ≤ 2 C L₀` (amortized `O(1)`
    rank per doubling round)! -/
theorem amortized_rank_necessary_for_behrend_half
    (m C L0 : Nat) (D L d : Nat → Nat)
    (hD0 : D 0 ≤ C * L0 ^ 2)
    (hL_top : ∀ j < m, L0 / 2 ≤ L j)
    (hcost : ∀ j < m, D (j + 1) + d j * L j ≤ D j) :
    (L0 / 2) * sumList (List.range m) d ≤ C * L0 ^ 2 := by
  have hbudget : ∀ k ≤ m, D k + sumList (List.range k) (fun j => d j * L j) ≤ D 0 := by
    intro k
    induction k with
    | zero => intro _; simp [sumList]
    | succ k ih =>
      intro hk
      rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
      have hih := ih (by omega)
      have hc := hcost k (by omega)
      omega
  have htot := hbudget m (Nat.le_refl m)
  have hlb : (L0 / 2) * sumList (List.range m) d ≤ sumList (List.range m) (fun j => d j * L j) := by
    rw [← sumList_mul_left]
    apply sumList_le_sumList; intro j hj
    have hjlt : j < m := List.mem_range.mp hj
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (d j) (hL_top j hjlt)
  omega

/-! ## Section 6: Theorem 1.4 — Constructive Discrete Fekete / Guerra–Toninelli Convergence Law -/

/-- Exact Non-Asymptotic Fekete Upper Bound: for ANY subadditive sequence `a : Nat → Nat`
    (`a(m+n) ≤ a(m) + a(n)`) with `a 0 = 0`, EVERY `k ≥ 1`, and EVERY `n ≥ 1`,
    `k * a(n) ≤ n * a(k) + k * max_{r < k} a(r)` (zero `Real`, zero `Classical.choice`!). -/
def maxPrefix (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.max (maxPrefix a k) (a k)

theorem le_maxPrefix (a : Nat → Nat) : ∀ k r : Nat, r < k → a r ≤ maxPrefix a k := by
  intro k
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    intro r hr
    unfold maxPrefix
    by_cases heq : r = k
    · subst heq; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih r (by omega)) (Nat.le_max_left _ _)

theorem subadditive_mul_le (a : Nat → Nat) (ha0 : a 0 = 0)
    (hsub : ∀ m n, a (m + n) ≤ a m + a n) (q k : Nat) :
    a (q * k) ≤ q * a k := by
  induction q with
  | zero => simp [ha0]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.le_trans (hsub (q * k) k) (Nat.add_le_add_right ih (a k))

/-- **HEADLINE THEOREM 1.4 (Constructive Quantitative Fekete / Guerra–Toninelli Log-Scale Criterion):**
    For EVERY subadditive sequence `a : Nat → Nat` (`a 0 = 0`, `a(m+n) ≤ a(m) + a(n)`),
    EVERY reference scale `k ≥ 1`, and EVERY rational slack `1 / M` (`M ≥ 1`), there is an explicit
    constructive threshold `N₀ = k * M * maxPrefix a k + 1` such that for ALL `n ≥ N₀`:
      `a(n) / n ≤ a(k) / k + 1 / M`   (cross-multiplied: `k * M * a(n) ≤ n * M * a(k) + k * n`).
    Applied to `Ψ(u) = log₂ Φ(2^u)`, Guerra–Toninelli log-log subadditivity forces `θ_k` to converge! -/
theorem constructive_fekete_guerra_toninelli_criterion
    (a : Nat → Nat) (ha0 : a 0 = 0) (hsub : ∀ m n, a (m + n) ≤ a m + a n)
    {k M : Nat} (hk : 1 ≤ k) :
    ∀ n : Nat, k * M * maxPrefix a k ≤ n →
      k * M * a n ≤ n * M * a k + k * n := by
  intro n hn
  let q := n / k
  let r := n % k
  have hdiv : q * k + r = n := by
    have := Nat.div_add_mod n k; rw [Nat.mul_comm] at this; exact this
  have hr : r < k := Nat.mod_lt n (by omega)
  have han : a n ≤ q * a k + maxPrefix a k := by
    calc a n = a (q * k + r) := by rw [hdiv]
      _ ≤ a (q * k) + a r := hsub (q * k) r
      _ ≤ q * a k + maxPrefix a k := Nat.add_le_add (subadditive_mul_le a ha0 hsub q k) (le_maxPrefix a k r hr)
  have hqk_le : q * k ≤ n := by omega
  calc k * M * a n
      ≤ k * M * (q * a k + maxPrefix a k) := Nat.mul_le_mul_left _ han
    _ = (q * k) * M * a k + k * M * maxPrefix a k := by
          rw [Nat.mul_add]; congr 1
          simp [Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ n * M * a k + n := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hqk_le)) hn
    _ ≤ n * M * a k + k * n := by
          apply Nat.add_le_add_left
          exact Nat.le_mul_of_pos_left n (by omega)

end MetaFrontier.Erdos142MetaBarriers
