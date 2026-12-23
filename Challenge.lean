/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Palomar Challenge Specification (`Challenge.lean`):
15 statement-only `Prop` specifications (3 per pillar across all 5 pillars).
Zero `sorry`, zero `axiom`. `Solution.lean` independently discharges every specification
and `VerifyAxioms.lean` audits `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
-/

import MetaFrontier.ExactRat
import MetaFrontier.Core
import MetaFrontier.Erdos142MetaBarriers
import MetaFrontier.KelleyMekaU2rAndFractionalEnergy
import MetaFrontier.MixedVanDerWaerdenBoundary
import MetaFrontier.AdditiveFlagAlgebrasAndMultiplicity
import MetaFrontier.OddKGowersAndRudinSquaresEnergy

namespace Challenge

open MetaFrontier
open MetaFrontier.Erdos142MetaBarriers
open MetaFrontier.KelleyMekaU2r
open MetaFrontier.MixedVdW
open MetaFrontier.AdditiveFlags
open MetaFrontier.OddKAndRudin

/-! ### Pillar 1: Erdős #142 Meta-Barriers -/

def FeketeExponentAndConstantOscillationBarrier : Prop :=
  ((phiOsc 0 = 0) ∧
   (∀ a b, a ≤ b → phiOsc a ≤ phiOsc b) ∧
   (∀ s t, phiOsc (s + t) ≤ phiOsc s + phiOsc t) ∧
   (∀ M N, phiInt (M * N) ≤ phiInt M + phiInt N) ∧
   (∀ t, QRat.ofNat t ≤ (phiOsc t) ^ 6 ∧ phiOsc t * phiOsc t ≤ QRat.ofNat t) ∧
   (∀ m, ∃ t ≥ m, phiOsc t * phiOsc t ≈q QRat.ofNat t) ∧
   (∀ m, ∃ t ≥ m, (phiOsc t) ^ 6 < QRat.ofNat (64 * t))) ∧
  ((psiConst 0 = 0) ∧
   (∀ a b, a ≤ b → psiConst a ≤ psiConst b) ∧
   (∀ s t, psiConst (s + t) ≤ psiConst s + psiConst t) ∧
   (∀ t, QRat.ofNat (16 * t) ≤ QRat.ofNat 25 * (psiConst t * psiConst t) ∧
         psiConst t * psiConst t ≤ QRat.ofNat t) ∧
   (∀ m, psiConst (16 ^ m) * psiConst (16 ^ m) ≈q QRat.ofNat (16 ^ m)) ∧
   (∀ m, QRat.ofNat 25 * (psiConst (4 * 16 ^ m) * psiConst (4 * 16 ^ m)) ≈q
         QRat.ofNat (16 * (4 * 16 ^ m))))

def UnamortizedRankWallAndAmortizationNecessity : Prop :=
  (∀ (R a b c : Nat) (D L d : Nat → Nat),
    (∀ j < R, L j ≤ L (j + 1) + 1) → L R = 0 →
    (∀ j < R, c * (L j) ^ a ≤ d j) →
    (∀ j < R, D (j + 1) + d j * (L j) ^ b ≤ D j) →
    c * (L 0) ^ (a + b + 1) ≤ (a + b + 1) * D 0) ∧
  (∀ (m C L0 : Nat) (D L d : Nat → Nat),
    D 0 ≤ C * L0 ^ 2 →
    (∀ j < m, L0 / 2 ≤ L j) →
    (∀ j < m, D (j + 1) + d j * L j ≤ D j) →
    (L0 / 2) * sumList (List.range m) d ≤ C * L0 ^ 2)

def ConstructiveFeketeGuerraToninelliCriterion : Prop :=
  ∀ (a : Nat → Nat), a 0 = 0 → (∀ m n, a (m + n) ≤ a m + a n) →
    ∀ (k M : Nat), 1 ≤ k → ∀ n : Nat, k * M * maxPrefix a k ≤ n →
      k * M * a n ≤ n * M * a k + k * n

/-! ### Pillar 2: Spectral-Positivity-Free `U^{2,2r}` / `U^{3,2r}` Sifting & Fractional Energy -/

def LengMilicevicU2r3ApSiftingAllR : Prop :=
  ∀ (N r : Nat) (f : Nat → Int) (B C : Nat → Bool),
    0 < N → Nat.gcd 2 N = 1 → 1 ≤ r →
    (Int.natAbs (ap3Form N f (indInt B) (indInt C))) ^ (4 * r) ≤
    (cardBool N B) ^ (2 * r) * (cardBool N C) ^ (4 * r - 1) * u2rMoment N r f

def HigherOrderU3r4ApSiftingAllR : Prop :=
  ∀ (N r : Nat) (f : Nat → Int) (B C D : Nat → Bool),
    0 < N → Nat.gcd 2 N = 1 → Nat.gcd 3 N = 1 → 1 ≤ r →
    (Int.natAbs (ap4Form N f (indInt B) (indInt C) (indInt D))) ^ (8 * r) ≤
    (cardBool N D) ^ (4 * r) * (cardBool N B) ^ (2 * r) *
    (cardBool N C) ^ (8 * r - 2) * u3rMoment N r f

def YaoZhiFractionalEnergyAndPopularCore : Prop :=
  (∀ (N : Nat) (A B : Nat → Bool) (k1 k k2 p q : Nat),
    k1 ≤ k → k ≤ k2 → 1 ≤ p + q → (p + q) * k = p * k1 + q * k2 →
    (higherEnergy N k A B) ^ (p + q) ≤
    (higherEnergy N k1 A B) ^ p * (higherEnergy N k2 A B) ^ q) ∧
  (∀ (N : Nat) (A B : Nat → Bool) (τ m : Nat),
    0 < N → 1 ≤ m →
    2 * τ * ((List.range N).filter (fun s => 0 < sumRep N A B s)).length ≤
      cardBool N A * cardBool N B →
    (cardBool N A * cardBool N B) ^ m ≤
    2 ^ m * (((List.range N).filter (fun s => τ ≤ sumRep N A B s)).length) ^ (m - 1) *
    higherEnergy N m A B)

/-! ### Pillar 3: Diagonal Mixed van der Waerden Boundary -/

def DiagonalMixedVdWCeilingIffPrime : Prop :=
  ∀ (k : Nat), 2 ≤ k → (IsExactMixedVdW k (k * (k - 1) + 1) ↔ IsPrime k)

def DiagonalMixedVdWShift2LowerAllK : Prop :=
  ∀ (p k : Nat), IsPrime p → p + 1 ≤ k →
    ∃ H : List Nat, IsHittingSet k ((k - 1) * p + 2) H ∧ H.length = k - 1

def DiagonalMixedVdWExactW2To6AndK10Jump : Prop :=
  IsExactMixedVdW 2 3 ∧ IsExactMixedVdW 3 7 ∧ IsExactMixedVdW 4 12 ∧
  IsExactMixedVdW 5 21 ∧ IsExactMixedVdW 6 28 ∧
  (IsHittingSet 10 68 witnessH10 ∧ witnessH10.length = 9 ∧ ¬ MixedVdWHolds 10 68)

/-! ### Pillar 4: Additive Flag Algebras & Ramsey Multiplicity -/

def Exact2Color3ApSchurAnd4ApFlagIdentities : Prop :=
  (∀ (N : Nat) (A : Nat → Bool), 0 < N → Nat.gcd 2 N = 1 →
    4 * ((ap3Count N A : Int) + (ap3Count N (compBool A) : Int)) =
    (N : Int) ^ 2 + 3 * (2 * (cardN N A : Int) - (N : Int)) ^ 2) ∧
  (∀ (N : Nat) (A : Nat → Bool), 0 < N →
    4 * ((schurCount N A : Int) + (schurCount N (compBool A) : Int)) =
    (N : Int) ^ 2 + 3 * (2 * (cardN N A : Int) - (N : Int)) ^ 2) ∧
  (∀ (N : Nat) (A : Nat → Bool), 0 < N → Nat.gcd 2 N = 1 → Nat.gcd 3 N = 1 →
    8 * ((ap4Count N A : Int) + (ap4Count N (compBool A) : Int)) =
    (N : Int) ^ 2 + 6 * (2 * (cardN N A : Int) - (N : Int)) ^ 2 + ap4FormZ N (signZ A))

def Infinite4ApAnd3Color3ApNonCommonalityAllM : Prop :=
  (∀ M : Nat, 0 < M →
    ap4Count (11 * M) qr11Periodic + ap4Count (11 * M) (compBool qr11Periodic) = 11 * M ^ 2 ∧
    8 * (ap4Count (11 * M) qr11Periodic + ap4Count (11 * M) (compBool qr11Periodic)) < (11 * M) ^ 2) ∧
  (∀ M : Nat, 0 < M →
    (∀ x < 19 * M, col19Periodic x < 3) ∧
    mono3ApCount (19 * M) col19Periodic = 25 * M ^ 2 ∧
    9 * mono3ApCount (19 * M) col19Periodic < (19 * M) ^ 2)

def FlagPSDSoundnessAnd3ColorMonoRainbowSOS : Prop :=
  (∀ (cert : FlagPSDCert) (φ : List QRat) (bound target : QRat),
    QRat.le (QRat.add bound (evalFlagSOS cert.terms φ)) target → QRat.le bound target) ∧
  (∀ (N : Nat) (col : Nat → Nat), 0 < N → Nat.gcd 2 N = 1 → (∀ x < N, col x < 3) →
    2 * (mono3ApCount N col : Int) =
    (rainbow3ApCount N col : Int) +
    ((cardN N (colorSet col 0) : Int) - (cardN N (colorSet col 1) : Int)) ^ 2 +
    ((cardN N (colorSet col 1) : Int) - (cardN N (colorSet col 2) : Int)) ^ 2 +
    ((cardN N (colorSet col 2) : Int) - (cardN N (colorSet col 0) : Int)) ^ 2)

/-! ### Pillar 5: Odd-`k = 5` Quartic-Norm Variety & Rudin Squares-in-AP Energy -/

def QuarticNormAnisotropyAndCardA5ClosedForm : Prop :=
  (∀ (p g ι u0 u1 u2 u3 : Nat),
    IsPrime p → p ≠ 2 → IsQuadNonRes p g → (p : Int) ∣ (ι : Int) * (ι : Int) + 1 →
    u0 < p → u1 < p → u2 < p → u3 < p → quarticNorm p g u0 u1 u2 u3 = 0 →
    u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0) ∧
  (∀ (p m : Nat), 2 ≤ p → 1 ≤ m →
    (trilinearRec p m).1 + (p ^ 4 - 1) * (trilinearRec p m).2 +
      (p ^ 3 - 1) * (p * (2 * p - 1)) ^ m = p ^ (3 * m + 3))

def OddK5DegenerateLociAndAlpha8Oracle : Prop :=
  (∀ (p α β γ : Nat), IsPrime p → α < p → β < p → γ < p → (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) →
    sumList (List.range p) (fun z => sumList (List.range p) (fun dz =>
      sumList (List.range p) (fun y => sumList (List.range p) (fun dy =>
        if (α * y * z + β * (dy * z + y * dz) + γ * dy * dz) % p = 0 then 1 else 0)))) ≤
    2 * p ^ 3) ∧
  (∀ (p α β γ δ : Nat), IsPrime p → α < p → β < p → γ < p → δ < p →
    (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) →
    sumList (List.range p) (fun z => sumList (List.range p) (fun za => sumList (List.range p) (fun zb =>
      sumList (List.range p) (fun y => sumList (List.range p) (fun ya => sumList (List.range p) (fun yb =>
        if (α * y * z + β * (ya * z + y * za + ya * za) +
            γ * (yb * z + y * zb + yb * zb) + δ * (ya * zb + yb * za)) % p = 0
        then 1 else 0)))))) ≤
    2 * p ^ 5) ∧
  (n4FiberCount5 0 = 1 ∧ n4FiberCount5 1 = 156 ∧
   cardA5_5_1 = 10045 ∧ ap5CountA5_5_1 = 11785 ∧
   18 * ap5CountA5_5_1 * (5 ^ 7) ^ 3 < cardA5_5_1 ^ 5)

def RudinSquaresApEnergyDivisorBottleneck : Prop :=
  (∀ (A : List Nat) (s : Nat), A.Nodup → 1 ≤ s → sqDiffRep A s ≤ divisorCount s) ∧
  (∀ (N a d M : Nat) (A : List Nat) (idx : Nat → Nat),
    1 ≤ N → 1 ≤ d → A.Nodup → (∀ x ∈ A, idx x < N) → (∀ x ∈ A, x * x = a + d * idx x) →
    (∀ x ∈ A, ∀ y ∈ A, y * y < x * x → divisorCount (x * x - y * y) ≤ M) →
    sumList (List.range (2 * N - 1)) (fun t => (sumRepList (A.map idx) t) ^ 2) ≤ (M + 1) * A.length ^ 2 ∧
    A.length ^ 2 ≤ (2 * N - 1) * (M + 1))

end Challenge
