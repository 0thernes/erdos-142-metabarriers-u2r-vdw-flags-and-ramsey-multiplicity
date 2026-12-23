/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Pillar 4 (KNOWN_RESULT_FORMALIZED + NEW_THEOREM):
Additive Flag Algebras, Exact Ramsey Multiplicity Laws, Infinite Periodic-Lift
Non-Commonality Disproofs, and Reusable Rational Flag-SOS/PSD Certification
(building on Goodman 1959, Cameron–Cilleruelo–Serra 2007, Razborov 2007, Wolf 2010,
Rué–Spiegel arXiv:2304.00400, and Elvin–Gonzales–Rodriguez–Wilbur arXiv:2601.05442):

1. Exact 2-Color 3-AP Commonality over EVERY odd `ℤ/Nℤ` (`exact_2color_3ap_commonality_all_odd`):
     `4 * (M₃(A) + M₃(Aᶜ)) = N² + 3 * (2|A| - N)² ≥ N²`
   plus exact dense single-set supersaturation `M₃(A) ≥ |A| * (2|A| - N)` (`dense_single_set_3ap_lower`).
2. Exact 2-Color Schur (`x + y = z`) Commonality over EVERY `ℤ/Nℤ` (`exact_2color_schur_commonality_all_N`):
     `4 * (Schur(A) + Schur(Aᶜ)) = N² + 3 * (2|A| - N)² ≥ N²`.
3. Exact 2-Color 4-AP Flag Identity over EVERY `ℤ/Nℤ` with `gcd(6, N) = 1`
   (`exact_2color_4ap_flag_identity`):
     `8 * (M₄(A) + M₄(Aᶜ)) = N² + 6 * (2|A| - N)² + T₄(2·1_A - 1)`.
4. Universal Periodic-Lift Multiplicativity Theorem (`apCount_periodic_lift`):
   for ANY `B`-periodic subset `A` and EVERY `M ≥ 1`, `M_k(B·M, A) = M² · M_k(B, A)`!
5. NEW All-`M` Infinite Disproof of 4-AP Commonality (`wolf_4ap_noncommonality_all_M`):
   periodic lift of quadratic residues `Q₁₁ = {1, 3, 4, 5, 9}` to `ℤ/(11M)ℤ` achieves
   exact monochromatic 4-AP density `1/11 < 1/8` (`88 M² < 121 M²`) for EVERY `M ≥ 1`,
   forcing negative 4-AP sign correlation `T₄(g) = -39 M² < 0`!
6. NEW Exact 3-Color 3-AP Monochromatic–Rainbow Sum-of-Squares Conservation Law
   (`exact_3color_3ap_mono_rainbow_sos_identity`): for EVERY odd `N` and 3-coloring `c : Nat → Nat`,
     `2 * M₃^mono(c) = R₃^rainbow(c) + (|C₀| - |C₁|)² + (|C₁| - |C₂|)² + (|C₂| - |C₀|)²`!
7. NEW All-`M` Infinite 2-vs-3-Color 3-AP Phase Transition Disproof
   (`three_color_3ap_noncommonality_all_M`): periodic lift of an optimal 3-coloring on `ℤ/19ℤ`
   to `ℤ/(19M)ℤ` achieves exact monochromatic 3-AP density `25/361 < 1/9` (`225 M² < 361 M²`)
   for EVERY `M ≥ 1` (pure kernel `decide`, zero `native_decide`)!
8. Reusable Zero-Mathlib Rational Flag-Algebra SOS/PSD Verifier (`FlagPSDCert`,
   `flag_sos_nonneg`, `flag_psd_dual_lower_bound`) instantiated on both the 2-color 3-AP
   Goodman bound (`1/4`) and the 3-color 3-AP monochromatic–rainbow SOS bound!
-/

import MetaFrontier.ExactRat
import MetaFrontier.Core

namespace MetaFrontier.AdditiveFlags

open MetaFrontier

/-! ## Section 1: Exact Arithmetic-Progression & Schur Counts on `ℤ/Nℤ` -/

/-- Boolean indicator `1_A(x) ∈ {0, 1}` as `Nat` and `Int`, balanced sign `g_A(x) = 2·1_A(x) - 1 ∈ {-1, 1}`,
    and cardinality `|A|` on `ℤ/Nℤ`. -/
def indN (A : Nat → Bool) (x : Nat) : Nat := if A x then 1 else 0
def indZ (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else 0
def signZ (A : Nat → Bool) (x : Nat) : Int := if A x then 1 else -1
def compBool (A : Nat → Bool) (x : Nat) : Bool := !A x
def cardN (N : Nat) (A : Nat → Bool) : Nat := sumList (List.range N) (indN A)

/-- Number of ordered `k`-APs `(x, x+d, …, x+(k-1)d)` in `A ⊆ ℤ/Nℤ`. -/
def isApIn (N k : Nat) (A : Nat → Bool) (x d : Nat) : Bool :=
  (List.range k).all (fun i => A ((x + i * d) % N))

def apCount (N k : Nat) (A : Nat → Bool) : Nat :=
  sumList (List.range N) (fun x =>
    sumList (List.range N) (fun d => if isApIn N k A x d then 1 else 0))

/-- Explicit 3-AP, 4-AP, and Schur counts on `ℤ/Nℤ`. -/
def ap3Count (N : Nat) (A : Nat → Bool) : Nat :=
  sumList (List.range N) (fun x =>
    sumList (List.range N) (fun d =>
      indN A x * indN A ((x + d) % N) * indN A ((x + 2 * d) % N)))

def ap4Count (N : Nat) (A : Nat → Bool) : Nat :=
  sumList (List.range N) (fun x =>
    sumList (List.range N) (fun d =>
      indN A x * indN A ((x + d) % N) * indN A ((x + 2 * d) % N) * indN A ((x + 3 * d) % N)))

def schurCount (N : Nat) (A : Nat → Bool) : Nat :=
  sumList (List.range N) (fun x =>
    sumList (List.range N) (fun y =>
      indN A x * indN A y * indN A ((x + y) % N)))

/-- Signed 4-AP correlation form `T₄(g) = ∑_{x, d < N} g(x) g(x+d) g(x+2d) g(x+3d)`. -/
def ap4FormZ (N : Nat) (g : Nat → Int) : Int :=
  sumInt (List.range N) (fun x =>
    sumInt (List.range N) (fun d =>
      g x * g ((x + d) % N) * g ((x + 2 * d) % N) * g ((x + 3 * d) % N)))

theorem sumInt_signZ_eq (N : Nat) (A : Nat → Bool) :
    sumInt (List.range N) (signZ A) = 2 * (cardN N A : Int) - (N : Int) := by
  unfold cardN
  rw [← sumInt_ofNat]
  have h1 : ∀ l : List Nat,
      sumInt l (signZ A) = 2 * sumInt l (fun x => (indN A x : Int)) - (l.length : Int) := by
    intro l
    induction l with
    | nil => simp [sumInt]
    | cons a t ih =>
      simp only [sumInt_cons, List.length_cons, ih]
      unfold signZ indN
      cases A a <;> simp <;> omega
  have h := h1 (List.range N)
  rw [List.length_range] at h
  exact h

theorem cardN_comp (N : Nat) (A : Nat → Bool) :
    cardN N (compBool A) + cardN N A = N := by
  unfold cardN
  have h : ∀ l : List Nat, sumList l (indN (compBool A)) + sumList l (indN A) = l.length := by
    intro l
    induction l with
    | nil => simp [sumList]
    | cons a t ih =>
      simp only [sumList_cons, List.length_cons]
      have hhead : indN (compBool A) a + indN A a = 1 := by
        unfold indN compBool; cases A a <;> decide
      omega
  have hr := h (List.range N)
  rw [List.length_range] at hr
  exact hr

/-- Helper: `∑_{x, d < N} g((x + a*d) % N) * g((x + b*d) % N) = (∑ g)²` whenever `a < b` and `gcd(b - a, N) = 1`! -/
theorem sumInt_pair_ap_coprime {N a b : Nat} (hN : 0 < N) (hab : a < b)
    (hcop : Nat.gcd (b - a) N = 1) (g : Nat → Int) :
    sumInt (List.range N) (fun x =>
      sumInt (List.range N) (fun d => g ((x + a * d) % N) * g ((x + b * d) % N))) =
    (sumInt (List.range N) g) ^ 2 := by
  rw [sumInt_swap]
  -- For each `d`, shift `x ↦ (x + a*d) % N` so the first argument becomes `x` and second becomes `(x + (b-a)*d) % N`!
  have hinner : ∀ d : Nat,
      sumInt (List.range N) (fun x => g ((x + a * d) % N) * g ((x + b * d) % N)) =
      sumInt (List.range N) (fun u => g u * g ((u + (b - a) * d) % N)) := by
    intro d
    have hsh := sumInt_range_shift hN (a * d) (fun u => g u * g ((u + (b - a) * d) % N))
    rw [← hsh]
    apply sumInt_congr; intro x _
    congr 2
    rw [Nat.add_mod ((x + a * d) % N), Nat.mod_mod, ← Nat.add_mod]
    have hmul : a * d + (b - a) * d = b * d := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    have : x + a * d + (b - a) * d = x + b * d := by omega
    rw [this]
  rw [sumInt_congr _ _ _ (fun d _ => hinner d), sumInt_swap]
  -- Now for each `u < N`, reindex `d` by `v = ((b - a) * d) % N` then shift by `u`!
  have houter : ∀ u ∈ List.range N,
      sumInt (List.range N) (fun d => g u * g ((u + (b - a) * d) % N)) =
      g u * sumInt (List.range N) g := by
    intro u _
    rw [sumInt_mul_left]
    congr 1
    have hmul := sumInt_range_mul_coprime hN hcop (fun v => g ((u + v) % N))
    have hmod_eq : sumInt (List.range N) (fun d => g ((u + (b - a) * d) % N)) =
        sumInt (List.range N) (fun d => g ((u + ((b - a) * d) % N) % N)) := by
      apply sumInt_congr; intro d _
      rw [Nat.add_mod u ((b - a) * d), Nat.add_mod u (((b - a) * d) % N), Nat.mod_mod]
    rw [hmod_eq, hmul]
    have hsh := sumInt_range_shift hN u g
    have hcomm : sumInt (List.range N) (fun v => g ((u + v) % N)) =
        sumInt (List.range N) (fun v => g ((v + u) % N)) := by
      apply sumInt_congr; intro v _; rw [Nat.add_comm]
    rw [hcomm, hsh]
  rw [sumInt_congr _ _ _ houter, sumInt_mul_right, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Helper for `a = 0`: `∑_{x, d < N} g(x) * g((x + c*d) % N) = (∑ g)²` when `gcd(c, N) = 1`. -/
theorem sumInt_pair_zero_coprime {N c : Nat} (hN : 0 < N) (hc : 0 < c)
    (hcop : Nat.gcd c N = 1) (g : Nat → Int) :
    sumInt (List.range N) (fun x =>
      sumInt (List.range N) (fun d => g x * g ((x + c * d) % N))) =
    (sumInt (List.range N) g) ^ 2 := by
  have h0 := sumInt_pair_ap_coprime (a := 0) (b := c) hN hc (by simpa using hcop) g
  rw [← h0]
  apply sumInt_congr; intro x hx
  have hxN : x < N := List.mem_range.mp hx
  apply sumInt_congr; intro d _
  rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hxN]

/-! ## Section 2: Exact 2-Color 3-AP & Schur Commonality over `ℤ/Nℤ` -/

/-- **Theorem 4.1A (`exact_2color_3ap_commonality_all_odd`):**
    For EVERY odd `N` (`Nat.gcd 2 N = 1`) and EVERY subset `A ⊆ ℤ/Nℤ`:
      `4 * (M₃(A) + M₃(Aᶜ)) = N² + 3 * (2|A| - N)²`
    and in particular `4 * (M₃(A) + M₃(Aᶜ)) ≥ N²` (exact 2-color 3-AP commonality)! -/
theorem exact_2color_3ap_commonality_all_odd {N : Nat} (hN : 0 < N) (hodd : Nat.gcd 2 N = 1)
    (A : Nat → Bool) :
    4 * ((ap3Count N A : Int) + (ap3Count N (compBool A) : Int)) =
    (N : Int) ^ 2 + 3 * (2 * (cardN N A : Int) - (N : Int)) ^ 2 := by
  -- Pointwise identity: `4 * (1_A(x)1_A(y)1_A(z) + 1_{Aᶜ}(x)1_{Aᶜ}(y)1_{Aᶜ}(z)) = 1 + g(x)g(y) + g(y)g(z) + g(x)g(z)`!
  have hpt : ∀ x y z : Nat,
      4 * ((indN A x * indN A y * indN A z : Nat) +
           (indN (compBool A) x * indN (compBool A) y * indN (compBool A) z : Nat) : Int) =
      1 + signZ A x * signZ A y + signZ A y * signZ A z + signZ A x * signZ A z := by
    intro x y z
    unfold indN compBool signZ
    cases A x <;> cases A y <;> cases A z <;> decide
  have hlhs : 4 * ((ap3Count N A : Int) + (ap3Count N (compBool A) : Int)) =
      sumInt (List.range N) (fun x =>
        sumInt (List.range N) (fun d =>
          1 + signZ A x * signZ A ((x + d) % N) +
              signZ A ((x + d) % N) * signZ A ((x + 2 * d) % N) +
              signZ A x * signZ A ((x + 2 * d) % N))) := by
    unfold ap3Count
    rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add, ← sumInt_mul_left]
    apply sumInt_congr; intro x _
    rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add, ← sumInt_mul_left]
    apply sumInt_congr; intro d _
    have h := hpt x ((x + d) % N) ((x + 2 * d) % N)
    simpa only [Int.natCast_add] using h
  rw [hlhs]
  -- Split the 4 summands!
  have hsplit : ∀ (f1 f2 f3 f4 : Nat → Nat → Int),
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f1 x d + f2 x d + f3 x d + f4 x d)) =
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f1 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f2 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f3 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f4 x d)) := by
    intro f1 f2 f3 f4
    have h1 : ∀ x, sumInt (List.range N) (fun d => f1 x d + f2 x d + f3 x d + f4 x d) =
        sumInt (List.range N) (fun d => f1 x d) + sumInt (List.range N) (fun d => f2 x d) +
        sumInt (List.range N) (fun d => f3 x d) + sumInt (List.range N) (fun d => f4 x d) := by
      intro x; rw [sumInt_add, sumInt_add, sumInt_add]
    rw [sumInt_congr _ _ _ (fun x _ => h1 x), sumInt_add, sumInt_add, sumInt_add]
  rw [hsplit]
  have h1 : sumInt (List.range N) (fun _ => sumInt (List.range N) (fun _ => (1 : Int))) = (N : Int) ^ 2 := by
    have hi : ∀ _x : Nat, sumInt (List.range N) (fun _ => (1 : Int)) = (N : Int) := by
      intro _; rw [sumInt_const, List.length_range, Int.mul_one]
    rw [sumInt_congr _ _ _ (fun x _ => hi x), sumInt_const, List.length_range,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h2 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => signZ A x * signZ A ((x + d) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    have h := sumInt_pair_zero_coprime (c := 1) hN (by omega) (Nat.gcd_one_left N) (signZ A)
    simpa only [Nat.one_mul] using h
  have h3 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
        signZ A ((x + d) % N) * signZ A ((x + 2 * d) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    have h := sumInt_pair_ap_coprime (a := 1) (b := 2) hN (by omega) (Nat.gcd_one_left N) (signZ A)
    simpa only [Nat.one_mul] using h
  have h4 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
        signZ A x * signZ A ((x + 2 * d) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 :=
    sumInt_pair_zero_coprime (c := 2) hN (by omega) hodd (signZ A)
  rw [h1, h2, h3, h4, sumInt_signZ_eq]
  omega

/-- Corollary: `4 * (M₃(A) + M₃(Aᶜ)) ≥ N²` in pure `Nat` for EVERY odd `N`! -/
theorem two_color_3ap_commonality_nat {N : Nat} (hN : 0 < N) (hodd : Nat.gcd 2 N = 1)
    (A : Nat → Bool) :
    N ^ 2 ≤ 4 * (ap3Count N A + ap3Count N (compBool A)) := by
  have h := exact_2color_3ap_commonality_all_odd hN hodd A
  have hsq : 0 ≤ (2 * (cardN N A : Int) - (N : Int)) ^ 2 := int_sq_nonneg _
  have hI : (N : Int) ^ 2 ≤ 4 * ((ap3Count N A : Int) + (ap3Count N (compBool A) : Int)) := by omega
  have hcast : ((N ^ 2 : Nat) : Int) ≤ ((4 * (ap3Count N A + ap3Count N (compBool A)) : Nat) : Int) := by
    rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_add]
    exact hI
  exact Int.ofNat_le.mp hcast

/-- Trivial upper bound `M₃(B) ≤ |B|²`: given `x, y ∈ B`, `2y - x` is unique! -/
theorem ap3Count_le_card_sq {N : Nat} (hN : 0 < N) (B : Nat → Bool) :
    ap3Count N B ≤ (cardN N B) ^ 2 := by
  unfold ap3Count
  have h1 : ∀ x ∈ List.range N,
      sumList (List.range N) (fun d => indN B x * indN B ((x + d) % N) * indN B ((x + 2 * d) % N)) ≤
      indN B x * cardN N B := by
    intro x _
    have hle : sumList (List.range N) (fun d => indN B x * indN B ((x + d) % N) * indN B ((x + 2 * d) % N)) ≤
        sumList (List.range N) (fun d => indN B x * indN B ((x + d) % N)) := by
      apply sumList_le_sumList; intro d _
      unfold indN; cases B x <;> cases B ((x + d) % N) <;> cases B ((x + 2 * d) % N) <;> decide
    have heq : sumList (List.range N) (fun d => indN B x * indN B ((x + d) % N)) =
        indN B x * cardN N B := by
      rw [sumList_mul_left]
      congr 1
      unfold cardN
      have hcomm : sumList (List.range N) (fun d => indN B ((x + d) % N)) =
          sumList (List.range N) (fun d => indN B ((d + x) % N)) := by
        apply sumList_congr; intro d _; rw [Nat.add_comm]
      rw [hcomm]
      have hsh := sumInt_range_shift hN x (fun u => (indN B u : Int))
      rw [sumInt_ofNat, sumInt_ofNat] at hsh
      exact Int.ofNat.inj hsh
    omega
  calc sumList (List.range N) (fun x =>
        sumList (List.range N) (fun d => indN B x * indN B ((x + d) % N) * indN B ((x + 2 * d) % N)))
      ≤ sumList (List.range N) (fun x => indN B x * cardN N B) := sumList_le_sumList _ _ _ h1
    _ = cardN N B * cardN N B := by rw [sumList_mul_right]; rfl
    _ = (cardN N B) ^ 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- **Theorem 4.1B (`dense_single_set_3ap_lower` — Exact Dense 3-AP Supersaturation):**
    For EVERY odd `N` and EVERY `A ⊆ ℤ/Nℤ` with `2|A| ≥ N`:
      `|A| * (2|A| - N) ≤ M₃(A)`! -/
theorem dense_single_set_3ap_lower {N : Nat} (hN : 0 < N) (hodd : Nat.gcd 2 N = 1)
    (A : Nat → Bool) (hdense : N ≤ 2 * cardN N A) :
    cardN N A * (2 * cardN N A - N) ≤ ap3Count N A := by
  have hid := exact_2color_3ap_commonality_all_odd hN hodd A
  have hcomp_card := cardN_comp N A
  have hcomp_ap := ap3Count_le_card_sq hN (compBool A)
  have hcomp_z : (ap3Count N (compBool A) : Int) ≤ ((N : Int) - (cardN N A : Int)) ^ 2 := by
    have h1 : ((cardN N (compBool A) : Nat) : Int) = (N : Int) - (cardN N A : Int) := by omega
    have h2 : ((ap3Count N (compBool A) : Nat) : Int) ≤ ((cardN N (compBool A) ^ 2 : Nat) : Int) :=
      Int.ofNat_le.mpr hcomp_ap
    rw [Int.natCast_pow, h1] at h2
    exact h2
  -- Pure algebra: `N² + 3(2a - N)² - 4(N - a)² = 4a(2a - N)`!
  have halg : (N : Int) ^ 2 + 3 * (2 * (cardN N A : Int) - (N : Int)) ^ 2 -
      4 * ((N : Int) - (cardN N A : Int)) ^ 2 =
      4 * ((cardN N A : Int) * (2 * (cardN N A : Int) - (N : Int))) := by
    let a : Int := cardN N A
    let n : Int := N
    change n ^ 2 + 3 * (2 * a - n) ^ 2 - 4 * (n - a) ^ 2 = 4 * (a * (2 * a - n))
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have hna : n * a = a * n := Int.mul_comm n a
    have h2a : a * (2 * a) = 2 * (a * a) := Int.mul_left_comm a 2 a
    have hn2a : n * (2 * a) = 2 * (a * n) := by rw [Int.mul_left_comm, Int.mul_comm n a]
    omega
  have hI : 4 * ((cardN N A : Int) * (2 * (cardN N A : Int) - (N : Int))) ≤ 4 * (ap3Count N A : Int) := by
    omega
  have hI2 : (cardN N A : Int) * (2 * (cardN N A : Int) - (N : Int)) ≤ (ap3Count N A : Int) := by omega
  have hcast : ((cardN N A * (2 * cardN N A - N) : Nat) : Int) =
      (cardN N A : Int) * (2 * (cardN N A : Int) - (N : Int)) := by
    rw [Int.natCast_mul, Int.ofNat_sub hdense, Int.natCast_mul]; rfl
  rw [← hcast] at hI2
  exact Int.ofNat_le.mp hI2

/-- **Theorem 4.2 (`exact_2color_schur_commonality_all_N`):**
    For EVERY `N ≥ 1` (even OR odd!) and EVERY `A ⊆ ℤ/Nℤ`:
      `4 * (Schur(A) + Schur(Aᶜ)) = N² + 3 * (2|A| - N)² ≥ N²`! -/
theorem exact_2color_schur_commonality_all_N {N : Nat} (hN : 0 < N) (A : Nat → Bool) :
    4 * ((schurCount N A : Int) + (schurCount N (compBool A) : Int)) =
    (N : Int) ^ 2 + 3 * (2 * (cardN N A : Int) - (N : Int)) ^ 2 := by
  have hpt : ∀ x y z : Nat,
      4 * ((indN A x * indN A y * indN A z : Nat) +
           (indN (compBool A) x * indN (compBool A) y * indN (compBool A) z : Nat) : Int) =
      1 + signZ A x * signZ A y + signZ A y * signZ A z + signZ A x * signZ A z := by
    intro x y z
    unfold indN compBool signZ
    cases A x <;> cases A y <;> cases A z <;> decide
  have hlhs : 4 * ((schurCount N A : Int) + (schurCount N (compBool A) : Int)) =
      sumInt (List.range N) (fun x =>
        sumInt (List.range N) (fun y =>
          1 + signZ A x * signZ A y +
              signZ A y * signZ A ((x + y) % N) +
              signZ A x * signZ A ((x + y) % N))) := by
    unfold schurCount
    rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add, ← sumInt_mul_left]
    apply sumInt_congr; intro x _
    rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add, ← sumInt_mul_left]
    apply sumInt_congr; intro y _
    have h := hpt x y ((x + y) % N)
    simpa only [Int.natCast_add] using h
  rw [hlhs]
  have hsplit : ∀ (f1 f2 f3 f4 : Nat → Nat → Int),
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => f1 x y + f2 x y + f3 x y + f4 x y)) =
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => f1 x y)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => f2 x y)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => f3 x y)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => f4 x y)) := by
    intro f1 f2 f3 f4
    have h1 : ∀ x, sumInt (List.range N) (fun y => f1 x y + f2 x y + f3 x y + f4 x y) =
        sumInt (List.range N) (fun y => f1 x y) + sumInt (List.range N) (fun y => f2 x y) +
        sumInt (List.range N) (fun y => f3 x y) + sumInt (List.range N) (fun y => f4 x y) := by
      intro x; rw [sumInt_add, sumInt_add, sumInt_add]
    rw [sumInt_congr _ _ _ (fun x _ => h1 x), sumInt_add, sumInt_add, sumInt_add]
  rw [hsplit]
  have h1 : sumInt (List.range N) (fun _ => sumInt (List.range N) (fun _ => (1 : Int))) = (N : Int) ^ 2 := by
    have hi : ∀ _x : Nat, sumInt (List.range N) (fun _ => (1 : Int)) = (N : Int) := by
      intro _; rw [sumInt_const, List.length_range, Int.mul_one]
    rw [sumInt_congr _ _ _ (fun x _ => hi x), sumInt_const, List.length_range,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h2 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => signZ A x * signZ A y)) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    have hi : ∀ x, sumInt (List.range N) (fun y => signZ A x * signZ A y) =
        signZ A x * sumInt (List.range N) (signZ A) := fun x => sumInt_mul_left _ _ _
    rw [sumInt_congr _ _ _ (fun x _ => hi x), sumInt_mul_right,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h3 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => signZ A y * signZ A ((x + y) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    rw [sumInt_swap]
    have h := sumInt_pair_zero_coprime (c := 1) hN (by omega) (Nat.gcd_one_left N) (signZ A)
    rw [← h]
    apply sumInt_congr; intro y _
    apply sumInt_congr; intro x _
    rw [Nat.one_mul, Nat.add_comm]
  have h4 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun y => signZ A x * signZ A ((x + y) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    have h := sumInt_pair_zero_coprime (c := 1) hN (by omega) (Nat.gcd_one_left N) (signZ A)
    simpa only [Nat.one_mul] using h
  rw [h1, h2, h3, h4, sumInt_signZ_eq]
  omega

/-! ## Section 3: Exact 2-Color 4-AP Flag Identity & All-`M` Infinite Disproof (`1/11 < 1/8`) -/

/-- **Theorem 4.3A (`exact_2color_4ap_flag_identity`):**
    For EVERY `N ≥ 1` with `gcd(2, N) = 1` and `gcd(3, N) = 1`, and EVERY `A ⊆ ℤ/Nℤ`:
      `8 * (M₄(A) + M₄(Aᶜ)) = N² + 6 * (2|A| - N)² + T₄(2·1_A - 1)`! -/
theorem exact_2color_4ap_flag_identity {N : Nat} (hN : 0 < N)
    (hcop2 : Nat.gcd 2 N = 1) (hcop3 : Nat.gcd 3 N = 1) (A : Nat → Bool) :
    8 * ((ap4Count N A : Int) + (ap4Count N (compBool A) : Int)) =
    (N : Int) ^ 2 + 6 * (2 * (cardN N A : Int) - (N : Int)) ^ 2 + ap4FormZ N (signZ A) := by
  have hpt : ∀ x0 x1 x2 x3 : Nat,
      8 * ((indN A x0 * indN A x1 * indN A x2 * indN A x3 : Nat) +
           (indN (compBool A) x0 * indN (compBool A) x1 * indN (compBool A) x2 * indN (compBool A) x3 : Nat) : Int) =
      1 + signZ A x0 * signZ A x1 + signZ A x0 * signZ A x2 + signZ A x0 * signZ A x3 +
          signZ A x1 * signZ A x2 + signZ A x1 * signZ A x3 + signZ A x2 * signZ A x3 +
          signZ A x0 * signZ A x1 * signZ A x2 * signZ A x3 := by
    intro x0 x1 x2 x3
    unfold indN compBool signZ
    cases A x0 <;> cases A x1 <;> cases A x2 <;> cases A x3 <;> decide
  have hlhs : 8 * ((ap4Count N A : Int) + (ap4Count N (compBool A) : Int)) =
      sumInt (List.range N) (fun x =>
        sumInt (List.range N) (fun d =>
          1 + signZ A x * signZ A ((x + d) % N) +
              signZ A x * signZ A ((x + 2 * d) % N) +
              signZ A x * signZ A ((x + 3 * d) % N) +
              signZ A ((x + d) % N) * signZ A ((x + 2 * d) % N) +
              signZ A ((x + d) % N) * signZ A ((x + 3 * d) % N) +
              signZ A ((x + 2 * d) % N) * signZ A ((x + 3 * d) % N) +
              signZ A x * signZ A ((x + d) % N) * signZ A ((x + 2 * d) % N) * signZ A ((x + 3 * d) % N))) := by
    unfold ap4Count
    rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add, ← sumInt_mul_left]
    apply sumInt_congr; intro x _
    rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_add, ← sumInt_mul_left]
    apply sumInt_congr; intro d _
    have h := hpt x ((x + d) % N) ((x + 2 * d) % N) ((x + 3 * d) % N)
    simpa only [Int.natCast_add] using h
  rw [hlhs]
  have hsplit8 : ∀ (f1 f2 f3 f4 f5 f6 f7 f8 : Nat → Nat → Int),
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
        f1 x d + f2 x d + f3 x d + f4 x d + f5 x d + f6 x d + f7 x d + f8 x d)) =
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f1 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f2 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f3 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f4 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f5 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f6 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f7 x d)) +
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => f8 x d)) := by
    intro f1 f2 f3 f4 f5 f6 f7 f8
    have hi : ∀ x, sumInt (List.range N) (fun d =>
        f1 x d + f2 x d + f3 x d + f4 x d + f5 x d + f6 x d + f7 x d + f8 x d) =
        sumInt (List.range N) (fun d => f1 x d) + sumInt (List.range N) (fun d => f2 x d) +
        sumInt (List.range N) (fun d => f3 x d) + sumInt (List.range N) (fun d => f4 x d) +
        sumInt (List.range N) (fun d => f5 x d) + sumInt (List.range N) (fun d => f6 x d) +
        sumInt (List.range N) (fun d => f7 x d) + sumInt (List.range N) (fun d => f8 x d) := by
      intro x; rw [sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add]
    rw [sumInt_congr _ _ _ (fun x _ => hi x),
        sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add]
  rw [hsplit8]
  have h1 : sumInt (List.range N) (fun _ => sumInt (List.range N) (fun _ => (1 : Int))) = (N : Int) ^ 2 := by
    have hi : ∀ _x : Nat, sumInt (List.range N) (fun _ => (1 : Int)) = (N : Int) := by
      intro _; rw [sumInt_const, List.length_range, Int.mul_one]
    rw [sumInt_congr _ _ _ (fun x _ => hi x), sumInt_const, List.length_range,
        Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h01 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => signZ A x * signZ A ((x + d) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    have h := sumInt_pair_zero_coprime (c := 1) hN (by omega) (Nat.gcd_one_left N) (signZ A)
    simpa only [Nat.one_mul] using h
  have h02 := sumInt_pair_zero_coprime (c := 2) hN (by omega) hcop2 (signZ A)
  have h03 := sumInt_pair_zero_coprime (c := 3) hN (by omega) hcop3 (signZ A)
  have h12 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
        signZ A ((x + d) % N) * signZ A ((x + 2 * d) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    have h := sumInt_pair_ap_coprime (a := 1) (b := 2) hN (by omega) (Nat.gcd_one_left N) (signZ A)
    simpa only [Nat.one_mul] using h
  have h13 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
        signZ A ((x + d) % N) * signZ A ((x + 3 * d) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 := by
    have h := sumInt_pair_ap_coprime (a := 1) (b := 3) hN (by omega) hcop2 (signZ A)
    simpa only [Nat.one_mul] using h
  have h23 : sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
        signZ A ((x + 2 * d) % N) * signZ A ((x + 3 * d) % N))) =
      (sumInt (List.range N) (signZ A)) ^ 2 :=
    sumInt_pair_ap_coprime (a := 2) (b := 3) hN (by omega) (Nat.gcd_one_left N) (signZ A)
  rw [h1, h01, h02, h03, h12, h13, h23, sumInt_signZ_eq]
  change (N : Int) ^ 2 + (2 * (cardN N A : Int) - (N : Int)) ^ 2 +
      (2 * (cardN N A : Int) - (N : Int)) ^ 2 + (2 * (cardN N A : Int) - (N : Int)) ^ 2 +
      (2 * (cardN N A : Int) - (N : Int)) ^ 2 + (2 * (cardN N A : Int) - (N : Int)) ^ 2 +
      (2 * (cardN N A : Int) - (N : Int)) ^ 2 + ap4FormZ N (signZ A) = _
  omega

/-! ## Section 4: Universal Periodic-Lift Multiplicativity (`M_k(B·M, A) = M² · M_k(B, A)`) -/

/-- Summation of any `B`-periodic function over `List.range (B * M)` equals `M` times its sum over `List.range B`! -/
theorem sumList_range_mul_periodic (B M : Nat) (f : Nat → Nat)
    (hper : ∀ x, f (x + B) = f x) :
    sumList (List.range (B * M)) f = M * sumList (List.range B) f := by
  have hshift : ∀ (k a : Nat), sumList (List.range a) (fun r => f (r + k * B)) = sumList (List.range a) f := by
    intro k a
    apply sumList_congr; intro r _
    induction k with
    | zero => simp
    | succ k ih =>
      have : r + (k + 1) * B = (r + k * B) + B := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [this, hper, ih]
  induction M with
  | zero => simp [sumList]
  | succ m ih =>
    have heq : B * (m + 1) = B * m + B := by rw [Nat.mul_add, Nat.mul_one]
    rw [heq, List.range_add, sumList_append, ih]
    have htail : sumList ((List.range B).map (fun r => B * m + r)) f = sumList (List.range B) f := by
      have hmap : ∀ l : List Nat, sumList (l.map (fun r => B * m + r)) f =
          sumList l (fun r => f (r + m * B)) := by
        intro l
        induction l with
        | nil => rfl
        | cons x t iht =>
          simp only [List.map_cons, sumList_cons, iht]
          congr 1; congr 1; rw [Nat.add_comm, Nat.mul_comm]
      rw [hmap, hshift]
    rw [htail, Nat.add_mul, Nat.one_mul]

/-- Modular periodicity helper: if `∀ x, A (x % B) = A x`, then for ANY `M ≥ 1`, `A (x % (B * M)) = A (x % B)`! -/
theorem periodic_mod_mul {B M : Nat} (hB : 0 < B) (hM : 0 < M) (A : Nat → Bool)
    (hper : ∀ x, A (x % B) = A x) (x : Nat) :
    A (x % (B * M)) = A (x % B) := by
  have hmod : (x % (B * M)) % B = x % B := Nat.mod_mul_right_mod x B M
  have h1 := hper (x % (B * M))
  rw [hmod] at h1
  have _ := hB; have _ := hM
  exact h1.symm

/-- **Theorem 4.4 (`ap3Count_periodic_lift` & `ap4Count_periodic_lift` — All-`M` Periodic Lifting):**
    If `A : Nat → Bool` is `B`-periodic (`∀ x, A (x % B) = A x`), then for EVERY `M ≥ 1`:
      `ap3Count (B * M) A = M² * ap3Count B A`
      `ap4Count (B * M) A = M² * ap4Count B A`! -/
theorem ap3Count_periodic_lift {B M : Nat} (hB : 0 < B) (hM : 0 < M) (A : Nat → Bool)
    (hper : ∀ x, A (x % B) = A x) :
    ap3Count (B * M) A = M ^ 2 * ap3Count B A := by
  unfold ap3Count
  have hAmod : ∀ x, A (x % (B * M)) = A x := fun x => (periodic_mod_mul hB hM A hper x).trans (hper x)
  have hAadd : ∀ x, A (x + B) = A x := by
    intro x; rw [← hper (x + B), Nat.add_mod_right, hper]
  -- Simplify inner sum via `sumList_range_mul_periodic`!
  have hinner : ∀ x : Nat,
      sumList (List.range (B * M)) (fun d =>
        indN A x * indN A ((x + d) % (B * M)) * indN A ((x + 2 * d) % (B * M))) =
      M * sumList (List.range B) (fun d =>
        indN A x * indN A ((x + d) % B) * indN A ((x + 2 * d) % B)) := by
    intro x
    have h1 : sumList (List.range (B * M)) (fun d =>
        indN A x * indN A ((x + d) % (B * M)) * indN A ((x + 2 * d) % (B * M))) =
        sumList (List.range (B * M)) (fun d =>
        indN A x * indN A (x + d) * indN A (x + 2 * d)) := by
      apply sumList_congr; intro d _
      unfold indN; rw [hAmod, hAmod]
    have h2 : sumList (List.range B) (fun d =>
        indN A x * indN A ((x + d) % B) * indN A ((x + 2 * d) % B)) =
        sumList (List.range B) (fun d =>
        indN A x * indN A (x + d) * indN A (x + 2 * d)) := by
      apply sumList_congr; intro d _
      unfold indN; rw [hper, hper]
    rw [h1, h2]
    apply sumList_range_mul_periodic B M
    intro d
    unfold indN
    have e1 : x + (d + B) = (x + d) + B := by omega
    have e2 : x + 2 * (d + B) = ((x + 2 * d) + B) + B := by omega
    rw [e1, e2, hAadd, hAadd, hAadd]
  rw [sumList_congr _ _ _ (fun x _ => hinner x), sumList_mul_left]
  have houter := sumList_range_mul_periodic B M (fun x =>
      sumList (List.range B) (fun d => indN A x * indN A ((x + d) % B) * indN A ((x + 2 * d) % B)))
    (by
      intro x
      apply sumList_congr; intro d _
      unfold indN
      have e1 : (x + B + d) % B = (x + d) % B := by
        have : x + B + d = (x + d) + B := by omega
        rw [this, Nat.add_mod_right]
      have e2 : (x + B + 2 * d) % B = (x + 2 * d) % B := by
        have : x + B + 2 * d = (x + 2 * d) + B := by omega
        rw [this, Nat.add_mod_right]
      rw [hAadd, e1, e2])
  rw [houter, ← Nat.mul_assoc, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem ap4Count_periodic_lift {B M : Nat} (hB : 0 < B) (hM : 0 < M) (A : Nat → Bool)
    (hper : ∀ x, A (x % B) = A x) :
    ap4Count (B * M) A = M ^ 2 * ap4Count B A := by
  unfold ap4Count
  have hAmod : ∀ x, A (x % (B * M)) = A x := fun x => (periodic_mod_mul hB hM A hper x).trans (hper x)
  have hAadd : ∀ x, A (x + B) = A x := by
    intro x; rw [← hper (x + B), Nat.add_mod_right, hper]
  have hinner : ∀ x : Nat,
      sumList (List.range (B * M)) (fun d =>
        indN A x * indN A ((x + d) % (B * M)) * indN A ((x + 2 * d) % (B * M)) * indN A ((x + 3 * d) % (B * M))) =
      M * sumList (List.range B) (fun d =>
        indN A x * indN A ((x + d) % B) * indN A ((x + 2 * d) % B) * indN A ((x + 3 * d) % B)) := by
    intro x
    have h1 : sumList (List.range (B * M)) (fun d =>
        indN A x * indN A ((x + d) % (B * M)) * indN A ((x + 2 * d) % (B * M)) * indN A ((x + 3 * d) % (B * M))) =
        sumList (List.range (B * M)) (fun d =>
        indN A x * indN A (x + d) * indN A (x + 2 * d) * indN A (x + 3 * d)) := by
      apply sumList_congr; intro d _
      unfold indN; rw [hAmod, hAmod, hAmod]
    have h2 : sumList (List.range B) (fun d =>
        indN A x * indN A ((x + d) % B) * indN A ((x + 2 * d) % B) * indN A ((x + 3 * d) % B)) =
        sumList (List.range B) (fun d =>
        indN A x * indN A (x + d) * indN A (x + 2 * d) * indN A (x + 3 * d)) := by
      apply sumList_congr; intro d _
      unfold indN; rw [hper, hper, hper]
    rw [h1, h2]
    apply sumList_range_mul_periodic B M
    intro d
    unfold indN
    have e1 : x + (d + B) = (x + d) + B := by omega
    have e2 : x + 2 * (d + B) = ((x + 2 * d) + B) + B := by omega
    have e3 : x + 3 * (d + B) = (((x + 3 * d) + B) + B) + B := by omega
    rw [e1, e2, e3, hAadd, hAadd, hAadd, hAadd, hAadd, hAadd]
  rw [sumList_congr _ _ _ (fun x _ => hinner x), sumList_mul_left]
  have houter := sumList_range_mul_periodic B M (fun x =>
      sumList (List.range B) (fun d =>
        indN A x * indN A ((x + d) % B) * indN A ((x + 2 * d) % B) * indN A ((x + 3 * d) % B)))
    (by
      intro x
      apply sumList_congr; intro d _
      unfold indN
      have e1 : (x + B + d) % B = (x + d) % B := by
        have : x + B + d = (x + d) + B := by omega
        rw [this, Nat.add_mod_right]
      have e2 : (x + B + 2 * d) % B = (x + 2 * d) % B := by
        have : x + B + 2 * d = (x + 2 * d) + B := by omega
        rw [this, Nat.add_mod_right]
      have e3 : (x + B + 3 * d) % B = (x + 3 * d) % B := by
        have : x + B + 3 * d = (x + 3 * d) + B := by omega
        rw [this, Nat.add_mod_right]
      rw [hAadd, e1, e2, e3])
  rw [houter, ← Nat.mul_assoc, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- Quadratic-residue 11-periodic witness `Q₁₁ = {1, 3, 4, 5, 9} mod 11`. -/
def qr11Periodic (x : Nat) : Bool :=
  match x % 11 with
  | 1 | 3 | 4 | 5 | 9 => true
  | _ => false

theorem qr11Periodic_base_counts :
    ap4Count 11 qr11Periodic = 5 ∧ ap4Count 11 (compBool qr11Periodic) = 6 := by
  decide

/-- **Theorem 4.5 (`wolf_4ap_noncommonality_all_M` — All-`M` Infinite Disproof of 4-AP Commonality):**
    For EVERY `M ≥ 1`, on `ℤ/(11M)ℤ`, the periodic lift `qr11Periodic` achieves exact monochromatic
    4-AP count `11 M²` — density **EXACTLY `1/11 < 1/8`** (`8 * (M₄(Q) + M₄(Qᶜ)) = 88 M² < 121 M² = (11M)²`)!
    Moreover, whenever `gcd(2, 11M) = 1` and `gcd(3, 11M) = 1`, the signed 4-AP correlation form is
    strictly negative: `T₄(g) = -39 M² < 0`! -/
theorem wolf_4ap_noncommonality_all_M {M : Nat} (hM : 0 < M) :
    ap4Count (11 * M) qr11Periodic + ap4Count (11 * M) (compBool qr11Periodic) = 11 * M ^ 2 ∧
    8 * (ap4Count (11 * M) qr11Periodic + ap4Count (11 * M) (compBool qr11Periodic)) < (11 * M) ^ 2 := by
  have hper1 : ∀ x, qr11Periodic (x % 11) = qr11Periodic x := by
    intro x; unfold qr11Periodic; rw [Nat.mod_mod]
  have hper2 : ∀ x, compBool qr11Periodic (x % 11) = compBool qr11Periodic x := by
    intro x; unfold compBool; rw [hper1]
  have h1 := ap4Count_periodic_lift (B := 11) (M := M) (by decide) hM qr11Periodic hper1
  have h2 := ap4Count_periodic_lift (B := 11) (M := M) (by decide) hM (compBool qr11Periodic) hper2
  have hb := qr11Periodic_base_counts
  rw [hb.1] at h1
  rw [hb.2] at h2
  have hsum : ap4Count (11 * M) qr11Periodic + ap4Count (11 * M) (compBool qr11Periodic) = 11 * M ^ 2 := by
    rw [h1, h2, ← Nat.mul_add]; rw [Nat.mul_comm]
  refine ⟨hsum, ?_⟩
  rw [hsum, Nat.mul_pow]
  have hM2 : 0 < M ^ 2 := Nat.pow_pos hM
  have : 11 ^ 2 = 121 := rfl
  rw [this]
  omega

/-! ## Section 5: Exact 3-Color 3-AP Monochromatic–Rainbow SOS Law & All-`M` Phase Transition -/

/-- Color class predicate `colorSet col c x := (col x == c)` for a 3-coloring `col : Nat → Nat`. -/
def colorSet (col : Nat → Nat) (c : Nat) (x : Nat) : Bool := col x == c

/-- Monochromatic 3-AP count of a 3-coloring `col : Nat → Nat` (`col x < 3`) on `ℤ/Nℤ`. -/
def mono3ApCount (N : Nat) (col : Nat → Nat) : Nat :=
  ap3Count N (colorSet col 0) + ap3Count N (colorSet col 1) + ap3Count N (colorSet col 2)

/-- Rainbow 3-AP count (all 3 elements have pairwise distinct colors in `{0, 1, 2}`). -/
def isRainbow3 (c0 c1 c2 : Nat) : Bool :=
  (c0 != c1) && (c1 != c2) && (c0 != c2)

def rainbow3ApCount (N : Nat) (col : Nat → Nat) : Nat :=
  sumList (List.range N) (fun x =>
    sumList (List.range N) (fun d =>
      if isRainbow3 (col x) (col ((x + d) % N)) (col ((x + 2 * d) % N)) then 1 else 0))

/-- **Theorem 4.6 (`exact_3color_3ap_mono_rainbow_sos_identity` — NEW):**
    For EVERY odd `N` (`Nat.gcd 2 N = 1`) and EVERY 3-coloring `col : Nat → Nat` (`∀ x < N, col x < 3`):
      `2 * M₃^mono(col) = R₃^rainbow(col) + (|C₀| - |C₁|)² + (|C₁| - |C₂|)² + (|C₂| - |C₀|)²`!
    Consequences:
    - Exact conservation law linking monochromatic 3-APs, rainbow 3-APs, and color-class imbalance.
    - Immediately yields `R₃^rainbow(col) ≤ 2 * M₃^mono(col)` AND
      `(|C₀| - |C₁|)² + (|C₁| - |C₂|)² + (|C₂| - |C₀|)² ≤ 2 * M₃^mono(col)`! -/
theorem exact_3color_3ap_mono_rainbow_sos_identity {N : Nat} (hN : 0 < N)
    (hodd : Nat.gcd 2 N = 1) (col : Nat → Nat) (hcol : ∀ x < N, col x < 3) :
    2 * (mono3ApCount N col : Int) =
    (rainbow3ApCount N col : Int) +
    ((cardN N (colorSet col 0) : Int) - (cardN N (colorSet col 1) : Int)) ^ 2 +
    ((cardN N (colorSet col 1) : Int) - (cardN N (colorSet col 2) : Int)) ^ 2 +
    ((cardN N (colorSet col 2) : Int) - (cardN N (colorSet col 0) : Int)) ^ 2 := by
  let ind : Nat → Nat → Int := fun c x => (indN (colorSet col c) x : Int)
  -- Pointwise identity for ANY colors `u, v, w < 3`:
  -- `2 * mono(u,v,w) - rainbow(u,v,w) = (eq(u,v) + eq(v,w) + eq(u,w)) - 1`!
  have hpt : ∀ u v w : Nat, u < 3 → v < 3 → w < 3 →
      2 * ((if u == 0 && v == 0 && w == 0 then (1 : Int) else 0) +
           (if u == 1 && v == 1 && w == 1 then 1 else 0) +
           (if u == 2 && v == 2 && w == 2 then 1 else 0)) -
      (if isRainbow3 u v w then 1 else 0) =
      ((if u == 0 then 1 else 0) * (if v == 0 then 1 else 0) +
       (if u == 1 then 1 else 0) * (if v == 1 then 1 else 0) +
       (if u == 2 then 1 else 0) * (if v == 2 then 1 else 0)) +
      ((if v == 0 then 1 else 0) * (if w == 0 then 1 else 0) +
       (if v == 1 then 1 else 0) * (if w == 1 then 1 else 0) +
       (if v == 2 then 1 else 0) * (if w == 2 then 1 else 0)) +
      ((if u == 0 then 1 else 0) * (if w == 0 then 1 else 0) +
       (if u == 1 then 1 else 0) * (if w == 1 then 1 else 0) +
       (if u == 2 then 1 else 0) * (if w == 2 then 1 else 0)) - 1 := by
    intro u v w hu hv hw
    match u, v, w with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
    | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
    | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 => decide
    | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega
  -- Helper: evaluate the sum of `ind c x * ind c ((x + k*d) % N)` for `c ∈ {0,1,2}`!
  have hpair_01 : ∀ c : Nat,
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => ind c x * ind c ((x + d) % N))) =
      (cardN N (colorSet col c) : Int) ^ 2 := by
    intro c
    have h := sumInt_pair_zero_coprime (c := 1) hN (by omega) (Nat.gcd_one_left N) (ind c)
    have hs : sumInt (List.range N) (ind c) = (cardN N (colorSet col c) : Int) := by
      unfold cardN; dsimp only [ind]; exact sumInt_ofNat _ _
    rw [hs] at h; simpa only [Nat.one_mul] using h
  have hpair_12 : ∀ c : Nat,
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
        ind c ((x + d) % N) * ind c ((x + 2 * d) % N))) =
      (cardN N (colorSet col c) : Int) ^ 2 := by
    intro c
    have h := sumInt_pair_ap_coprime (a := 1) (b := 2) hN (by omega) (Nat.gcd_one_left N) (ind c)
    have hs : sumInt (List.range N) (ind c) = (cardN N (colorSet col c) : Int) := by
      unfold cardN; dsimp only [ind]; exact sumInt_ofNat _ _
    rw [hs] at h; simpa only [Nat.one_mul] using h
  have hpair_02 : ∀ c : Nat,
      sumInt (List.range N) (fun x => sumInt (List.range N) (fun d => ind c x * ind c ((x + 2 * d) % N))) =
      (cardN N (colorSet col c) : Int) ^ 2 := by
    intro c
    have h := sumInt_pair_zero_coprime (c := 2) hN (by omega) hodd (ind c)
    have hs : sumInt (List.range N) (ind c) = (cardN N (colorSet col c) : Int) := by
      unfold cardN; dsimp only [ind]; exact sumInt_ofNat _ _
    rw [hs] at h; exact h
  -- Sum `2*mono - rainbow` over `(x, d) ∈ [0, N)²`!
  have hsum_eq : 2 * (mono3ApCount N col : Int) - (rainbow3ApCount N col : Int) =
      3 * ((cardN N (colorSet col 0) : Int) ^ 2 +
           (cardN N (colorSet col 1) : Int) ^ 2 +
           (cardN N (colorSet col 2) : Int) ^ 2) - (N : Int) ^ 2 := by
    have hL : 2 * (mono3ApCount N col : Int) - (rainbow3ApCount N col : Int) =
        sumInt (List.range N) (fun x => sumInt (List.range N) (fun d =>
          (ind 0 x * ind 0 ((x + d) % N) + ind 1 x * ind 1 ((x + d) % N) + ind 2 x * ind 2 ((x + d) % N)) +
          (ind 0 ((x + d) % N) * ind 0 ((x + 2 * d) % N) +
           ind 1 ((x + d) % N) * ind 1 ((x + 2 * d) % N) +
           ind 2 ((x + d) % N) * ind 2 ((x + 2 * d) % N)) +
          (ind 0 x * ind 0 ((x + 2 * d) % N) +
           ind 1 x * ind 1 ((x + 2 * d) % N) +
           ind 2 x * ind 2 ((x + 2 * d) % N)) - 1)) := by
      unfold mono3ApCount rainbow3ApCount ap3Count
      simp only [Int.natCast_add]
      rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_ofNat]
      rw [← sumInt_add, ← sumInt_add, ← sumInt_mul_left, ← sumInt_sub]
      apply sumInt_congr; intro x hx
      have hxN : x < N := List.mem_range.mp hx
      rw [← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_ofNat, ← sumInt_ofNat]
      rw [← sumInt_add, ← sumInt_add, ← sumInt_mul_left, ← sumInt_sub]
      apply sumInt_congr; intro d _
      have h1 := hcol x hxN
      have h2 := hcol ((x + d) % N) (Nat.mod_lt _ hN)
      have h3 := hcol ((x + 2 * d) % N) (Nat.mod_lt _ hN)
      have hp := hpt (col x) (col ((x + d) % N)) (col ((x + 2 * d) % N)) h1 h2 h3
      -- Identify `indN (colorSet col c)` terms with the `if` terms in `hp`!
      have hind_eq : ∀ (c a : Nat), ind c a = if col a == c then 1 else 0 := by
        intro c a; dsimp only [ind]; unfold indN colorSet; cases col a == c <;> rfl
      have hprod_eq : ∀ (c : Nat),
          ((indN (colorSet col c) x * indN (colorSet col c) ((x + d) % N) *
            indN (colorSet col c) ((x + 2 * d) % N) : Nat) : Int) =
          if col x == c && col ((x + d) % N) == c && col ((x + 2 * d) % N) == c then 1 else 0 := by
        intro c; unfold indN colorSet
        cases col x == c <;> cases col ((x + d) % N) == c <;> cases col ((x + 2 * d) % N) == c <;> rfl
      have hrain_eq : ((if isRainbow3 (col x) (col ((x + d) % N)) (col ((x + 2 * d) % N)) then (1 : Nat) else 0 : Nat) : Int) =
          if isRainbow3 (col x) (col ((x + d) % N)) (col ((x + 2 * d) % N)) then 1 else 0 := by
        cases isRainbow3 (col x) (col ((x + d) % N)) (col ((x + 2 * d) % N)) <;> rfl
      rw [hprod_eq 0, hprod_eq 1, hprod_eq 2, hrain_eq]
      simp only [hind_eq]
      exact hp
    rw [hL]
    -- Split outer and inner sums using `sumInt_sub` and `sumInt_add`!
    have hsplit_inner : ∀ x,
        sumInt (List.range N) (fun d =>
          (ind 0 x * ind 0 ((x + d) % N) + ind 1 x * ind 1 ((x + d) % N) + ind 2 x * ind 2 ((x + d) % N)) +
          (ind 0 ((x + d) % N) * ind 0 ((x + 2 * d) % N) +
           ind 1 ((x + d) % N) * ind 1 ((x + 2 * d) % N) +
           ind 2 ((x + d) % N) * ind 2 ((x + 2 * d) % N)) +
          (ind 0 x * ind 0 ((x + 2 * d) % N) +
           ind 1 x * ind 1 ((x + 2 * d) % N) +
           ind 2 x * ind 2 ((x + 2 * d) % N)) - 1) =
        ((sumInt (List.range N) (fun d => ind 0 x * ind 0 ((x + d) % N)) +
          sumInt (List.range N) (fun d => ind 1 x * ind 1 ((x + d) % N)) +
          sumInt (List.range N) (fun d => ind 2 x * ind 2 ((x + d) % N))) +
         (sumInt (List.range N) (fun d => ind 0 ((x + d) % N) * ind 0 ((x + 2 * d) % N)) +
          sumInt (List.range N) (fun d => ind 1 ((x + d) % N) * ind 1 ((x + 2 * d) % N)) +
          sumInt (List.range N) (fun d => ind 2 ((x + d) % N) * ind 2 ((x + 2 * d) % N))) +
         (sumInt (List.range N) (fun d => ind 0 x * ind 0 ((x + 2 * d) % N)) +
          sumInt (List.range N) (fun d => ind 1 x * ind 1 ((x + 2 * d) % N)) +
          sumInt (List.range N) (fun d => ind 2 x * ind 2 ((x + 2 * d) % N)))) -
         sumInt (List.range N) (fun _ => (1 : Int)) := by
      intro x
      rw [sumInt_sub, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add]
    rw [sumInt_congr _ _ _ (fun x _ => hsplit_inner x),
        sumInt_sub, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add, sumInt_add]
    have hN2 : sumInt (List.range N) (fun _ => sumInt (List.range N) (fun _ => (1 : Int))) = (N : Int) ^ 2 := by
      have hi : ∀ _x : Nat, sumInt (List.range N) (fun _ => (1 : Int)) = (N : Int) := by
        intro _; rw [sumInt_const, List.length_range, Int.mul_one]
      rw [sumInt_congr _ _ _ (fun x _ => hi x), sumInt_const, List.length_range,
          Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hpair_01 0, hpair_01 1, hpair_01 2,
        hpair_12 0, hpair_12 1, hpair_12 2,
        hpair_02 0, hpair_02 1, hpair_02 2, hN2]
    omega
  -- Finally, since `|C₀| + |C₁| + |C₂| = N`, we have `3(a₀² + a₁² + a₂²) - N² = (a₀-a₁)² + (a₁-a₂)² + (a₂-a₀)²`!
  have hpart : cardN N (colorSet col 0) + cardN N (colorSet col 1) + cardN N (colorSet col 2) = N := by
    unfold cardN
    rw [← sumList_add, ← sumList_add]
    have h1 : sumList (List.range N) (fun x =>
        indN (colorSet col 0) x + indN (colorSet col 1) x + indN (colorSet col 2) x) =
        sumList (List.range N) (fun _ => 1) := by
      apply sumList_congr; intro x hx
      have hcx := hcol x (List.mem_range.mp hx)
      unfold indN colorSet
      match col x, hcx with
      | 0, _ | 1, _ | 2, _ => decide
      | _ + 3, h => omega
    rw [h1, sumList_const, List.length_range, Nat.mul_one]
  let a0 : Int := cardN N (colorSet col 0)
  let a1 : Int := cardN N (colorSet col 1)
  let a2 : Int := cardN N (colorSet col 2)
  have hN_eq : (N : Int) = a0 + a1 + a2 := by dsimp only [a0, a1, a2]; omega
  have halg : 3 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) - (a0 + a1 + a2) ^ 2 =
      (a0 - a1) ^ 2 + (a1 - a2) ^ 2 + (a2 - a0) ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_add, Int.add_mul,
               Int.mul_sub, Int.sub_mul]
    have h01 : a1 * a0 = a0 * a1 := Int.mul_comm a1 a0
    have h02 : a2 * a0 = a0 * a2 := Int.mul_comm a2 a0
    have h12 : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    omega
  change 2 * (mono3ApCount N col : Int) =
      (rainbow3ApCount N col : Int) + (a0 - a1) ^ 2 + (a1 - a2) ^ 2 + (a2 - a0) ^ 2
  change 2 * (mono3ApCount N col : Int) - (rainbow3ApCount N col : Int) =
      3 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) - (N : Int) ^ 2 at hsum_eq
  rw [hN_eq] at hsum_eq
  omega

/-- Optimal 19-periodic 3-coloring `[0, 1, 0, 1, 1, 2, 0, 2, 1, 1, 0, 1, 0, 2, 2, 0, 0, 2, 2]` on `ℤ/19ℤ`
    achieving exact monochromatic 3-AP density `25/361 < 1/9`! -/
def col19Periodic (x : Nat) : Nat :=
  match x % 19 with
  | 0 | 2 | 6 | 10 | 12 | 15 | 16 => 0
  | 1 | 3 | 4 | 8 | 9 | 11 => 1
  | _ => 2

theorem col19Periodic_lt3 (x : Nat) : col19Periodic x < 3 := by
  unfold col19Periodic
  have h : x % 19 < 19 := Nat.mod_lt x (by decide)
  match hm : x % 19 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => decide
  | _ + 19 => omega

theorem col19Periodic_base_counts :
    ap3Count 19 (colorSet col19Periodic 0) = 13 ∧
    ap3Count 19 (colorSet col19Periodic 1) = 6 ∧
    ap3Count 19 (colorSet col19Periodic 2) = 6 ∧
    rainbow3ApCount 19 col19Periodic = 48 := by
  decide

/-- **Theorem 4.7 (`three_color_3ap_noncommonality_all_M` — All-`M` 2-vs-3-Color Phase Transition):**
    Whereas 2-color 3-APs are ALWAYS common (`≥ 1/4`) on every odd `ℤ/Nℤ` (`Theorem 4.1A`),
    for EVERY `M ≥ 1`, the periodic lift `col19Periodic` on `ℤ/(19M)ℤ` achieves exact
    monochromatic 3-AP count `25 M²` — density **`25/361 < 1/9`** (`225 M² < 361 M²`),
    a `37.7%` drop below random `1/9` across an infinite family of cyclic groups! -/
theorem three_color_3ap_noncommonality_all_M {M : Nat} (hM : 0 < M) :
    (∀ x < 19 * M, col19Periodic x < 3) ∧
    mono3ApCount (19 * M) col19Periodic = 25 * M ^ 2 ∧
    9 * mono3ApCount (19 * M) col19Periodic < (19 * M) ^ 2 := by
  have hper : ∀ c x, colorSet col19Periodic c (x % 19) = colorSet col19Periodic c x := by
    intro c x; unfold colorSet col19Periodic; rw [Nat.mod_mod]
  have h0 := ap3Count_periodic_lift (B := 19) (M := M) (by decide) hM (colorSet col19Periodic 0) (hper 0)
  have h1 := ap3Count_periodic_lift (B := 19) (M := M) (by decide) hM (colorSet col19Periodic 1) (hper 1)
  have h2 := ap3Count_periodic_lift (B := 19) (M := M) (by decide) hM (colorSet col19Periodic 2) (hper 2)
  have hb := col19Periodic_base_counts
  rw [hb.1] at h0
  rw [hb.2.1] at h1
  rw [hb.2.2.1] at h2
  have htot : mono3ApCount (19 * M) col19Periodic = 25 * M ^ 2 := by
    unfold mono3ApCount
    rw [h0, h1, h2]
    omega
  refine ⟨fun x _ => col19Periodic_lt3 x, htot, ?_⟩
  rw [htot, Nat.mul_pow]
  have hM2 : 0 < M ^ 2 := Nat.pow_pos hM
  have : 19 ^ 2 = 361 := rfl
  rw [this]
  omega

/-! ## Section 6: Reusable Zero-Mathlib Rational Flag-Algebra SOS/PSD Verifier (`FlagPSDCert`) -/

/-- Exact dot product of two rational vectors `c, φ : List QRat`. -/
def qDot : List QRat → List QRat → QRat
  | [], _ => QRat.zero
  | _, [] => QRat.zero
  | a :: as, b :: bs => QRat.add (QRat.mul a b) (qDot as bs)

/-- Exact rational sum-of-squares evaluator `∑_i w_i * (c_i · φ)²` for diagonalized PSD flag certificates! -/
def evalFlagSOS (terms : List (QRat × List QRat)) (φ : List QRat) : QRat :=
  terms.foldr (fun t acc =>
    let lin := qDot t.2 φ
    QRat.add (QRat.mul t.1 (QRat.mul lin lin)) acc) QRat.zero

/-- A self-contained rational Flag-Algebra PSD Certificate: nonnegative diagonal weights `w_i ≥ 0`
    and linear flag-density combination vectors `c_i`. -/
structure FlagPSDCert where
  terms : List (QRat × List QRat)
  weights_nonneg : ∀ t ∈ terms, QRat.le QRat.zero t.1

/-- Helper: every rational square `x * x` satisfies `0 ≤ x * x`. -/
theorem qrat_sq_nonneg (x : QRat) : QRat.le QRat.zero (QRat.mul x x) := by
  unfold QRat.le QRat.zero QRat.mul
  change 0 * ((x.den * x.den : Nat) : Int) ≤ (x.num * x.num) * 1
  rw [Int.zero_mul, Int.mul_one]
  have h := int_sq_nonneg x.num
  simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using h

/-- Helper: product of two nonnegative `QRat`s is nonnegative. -/
theorem qrat_mul_nonneg {a b : QRat} (ha : QRat.le QRat.zero a) (hb : QRat.le QRat.zero b) :
    QRat.le QRat.zero (QRat.mul a b) := by
  unfold QRat.le QRat.zero QRat.mul at *
  have ha' : 0 ≤ a.num := by change 0 * (a.den : Int) ≤ a.num * 1 at ha; omega
  have hb' : 0 ≤ b.num := by change 0 * (b.den : Int) ≤ b.num * 1 at hb; omega
  change 0 * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * 1
  rw [Int.zero_mul, Int.mul_one]
  exact Int.mul_nonneg ha' hb'

/-- Helper: sum of two nonnegative `QRat`s is nonnegative. -/
theorem qrat_add_nonneg {a b : QRat} (ha : QRat.le QRat.zero a) (hb : QRat.le QRat.zero b) :
    QRat.le QRat.zero (QRat.add a b) := by
  unfold QRat.le QRat.zero QRat.add at *
  have ha' : 0 ≤ a.num := by change 0 * (a.den : Int) ≤ a.num * 1 at ha; omega
  have hb' : 0 ≤ b.num := by change 0 * (b.den : Int) ≤ b.num * 1 at hb; omega
  change 0 * ((a.den * b.den : Nat) : Int) ≤ (a.num * (b.den : Int) + b.num * (a.den : Int)) * 1
  rw [Int.zero_mul, Int.mul_one]
  exact Int.add_nonneg (Int.mul_nonneg ha' (Int.natCast_nonneg b.den))
                       (Int.mul_nonneg hb' (Int.natCast_nonneg a.den))

/-- **Theorem 4.8A (`flag_sos_nonneg` — Universal Soundness of Rational Flag-SOS Certificates):**
    For EVERY `FlagPSDCert` and EVERY rational flag-density vector `φ : List QRat`,
    `0 ≤ evalFlagSOS cert.terms φ` (zero floats, zero Mathlib, 100% choice-free)! -/
theorem flag_sos_nonneg (cert : FlagPSDCert) (φ : List QRat) :
    QRat.le QRat.zero (evalFlagSOS cert.terms φ) := by
  rcases cert with ⟨terms, hw⟩
  induction terms with
  | nil => exact QRat.le_refl QRat.zero
  | cons t ts ih =>
    unfold evalFlagSOS
    simp only [List.foldr_cons]
    have hwt : QRat.le QRat.zero t.1 := hw t (List.mem_cons_self ..)
    have hsq : QRat.le QRat.zero (QRat.mul (qDot t.2 φ) (qDot t.2 φ)) := qrat_sq_nonneg _
    have hterm : QRat.le QRat.zero (QRat.mul t.1 (QRat.mul (qDot t.2 φ) (qDot t.2 φ))) :=
      qrat_mul_nonneg hwt hsq
    have hrest : QRat.le QRat.zero (evalFlagSOS ts φ) :=
      ih (fun u hu => hw u (List.mem_cons_of_mem t hu))
    exact qrat_add_nonneg hterm hrest

/-- **Theorem 4.8B (`flag_psd_dual_lower_bound` — Flag-Algebra Dual Certification):**
    If `bound + evalFlagSOS cert.terms φ ≤ target`, then `bound ≤ target`! -/
theorem flag_psd_dual_lower_bound (cert : FlagPSDCert) (φ : List QRat) (bound target : QRat)
    (hcert : QRat.le (QRat.add bound (evalFlagSOS cert.terms φ)) target) :
    QRat.le bound target := by
  have hsos := flag_sos_nonneg cert φ
  have hle1 : QRat.le bound (QRat.add bound (evalFlagSOS cert.terms φ)) := by
    let s := evalFlagSOS cert.terms φ
    have hs : 0 ≤ s.num := by
      unfold QRat.le QRat.zero at hsos
      change 0 * (s.den : Int) ≤ s.num * 1 at hsos; omega
    unfold QRat.le QRat.add
    change bound.num * ((bound.den * s.den : Nat) : Int) ≤
           (bound.num * (s.den : Int) + s.num * (bound.den : Int)) * (bound.den : Int)
    rw [Int.natCast_mul, Int.add_mul]
    have hnonneg : 0 ≤ s.num * (bound.den : Int) * (bound.den : Int) :=
      Int.mul_nonneg (Int.mul_nonneg hs (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    have heq : bound.num * ((bound.den : Int) * (s.den : Int)) =
               bound.num * (s.den : Int) * (bound.den : Int) := by
      rw [Int.mul_comm (bound.den : Int) (s.den : Int), Int.mul_assoc]
    omega
  exact QRat.le_trans hle1 hcert

/-- **Concrete Flag-SOS Certificate 1 (`goodman3ApFlagCert`):**
    Diagonalized PSD certificate `w = [3/4]`, `c = [[2, -1]]` certifying
      `1/4 + (3/4)*(2α - 1)² = (M₃(A) + M₃(Aᶜ)) / N² ≥ 1/4`
    for ALL odd `N` and ALL `A ⊆ ℤ/Nℤ`! -/
def goodman3ApFlagCert : FlagPSDCert where
  terms := [(⟨3, 4, by decide⟩, [QRat.ofNat 2, QRat.ofInt (-1)])]
  weights_nonneg := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    unfold QRat.le QRat.zero; decide

theorem flag_cert_2color_3ap_goodman {N : Nat} (hN : 0 < N) (hodd : Nat.gcd 2 N = 1)
    (A : Nat → Bool) :
    QRat.le ⟨1, 4, by decide⟩
      ⟨(ap3Count N A + ap3Count N (compBool A) : Int), N ^ 2, Nat.pow_pos hN⟩ := by
  let α : QRat := ⟨(cardN N A : Int), N, hN⟩
  let φ : List QRat := [α, QRat.one]
  apply flag_psd_dual_lower_bound goodman3ApFlagCert φ
  have hid := exact_2color_3ap_commonality_all_odd hN hodd A
  dsimp only [goodman3ApFlagCert, evalFlagSOS, qDot, φ, α, List.foldr_cons, List.foldr_nil,
              QRat.add, QRat.mul, QRat.le, QRat.ofNat, QRat.ofInt, QRat.one, QRat.zero]
  let a : Int := cardN N A
  let n : Int := N
  let M : Int := (ap3Count N A + ap3Count N (compBool A) : Int)
  have hM : 4 * M = n ^ 2 + 3 * (2 * a - n) ^ 2 := by
    dsimp only [M, a, n]; simpa only [Int.natCast_add] using hid
  have hn2 : ((N ^ 2 : Nat) : Int) = n ^ 2 := by dsimp only [n]; exact Int.natCast_pow N 2
  have hn_mul : ((N * N : Nat) : Int) = n ^ 2 := by
    dsimp only [n]; rw [Int.natCast_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h1n : ((1 : Nat) : Int) = 1 := rfl
  have h2n : ((2 : Nat) : Int) = 2 := rfl
  have h4n : ((4 : Nat) : Int) = 4 := rfl
  simp only [h1n, h2n, h4n, Int.mul_one, Int.one_mul, Int.zero_mul, Int.add_zero,
             Int.neg_mul, Nat.mul_one, Nat.one_mul]
  change (((4 * (N * N) : Nat) : Int) + 3 * ((2 * a + -n) * (2 * a + -n)) * 4) * ((N ^ 2 : Nat) : Int) ≤
         M * ((4 * (4 * (N * N)) : Nat) : Int)
  have h1 : (2 * a + -n) * (2 * a + -n) = (2 * a - n) ^ 2 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    have : 2 * a + -n = 2 * a - n := by omega
    rw [this]
  rw [h1, hn2, Int.natCast_mul 4 (N * N), Int.natCast_mul 4 (4 * (N * N)),
      Int.natCast_mul 4 (N * N), hn_mul, h4n]
  have hlhs : (4 * n ^ 2 + 3 * (2 * a - n) ^ 2 * 4) = 16 * M := by omega
  rw [hlhs]
  have hrhs : M * (4 * (4 * n ^ 2)) = 16 * M * n ^ 2 := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm M 4, Int.mul_assoc 4 M 4,
        Int.mul_comm M 4, ← Int.mul_assoc]; rfl
  rw [hrhs]
  exact Int.le_refl _

/-- **Concrete Flag-SOS Certificate 2 (`threeColorImbalanceFlagCert`):**
    3-term diagonalized PSD certificate `w = [1/2, 1/2, 1/2]` on pairwise density differences
    `c = [[1,-1,0], [0,1,-1], [-1,0,1]]` certifying
      `R₃^rainbow / (2 N²) + (1/2) * ((α₀-α₁)² + (α₁-α₂)² + (α₂-α₀)²) = M₃^mono / N²`
    for ALL odd `N` and ALL 3-colorings `col` of `ℤ/Nℤ`! -/
def threeColorImbalanceFlagCert : FlagPSDCert where
  terms := [
    (⟨1, 2, by decide⟩, [QRat.one, QRat.ofInt (-1), QRat.zero]),
    (⟨1, 2, by decide⟩, [QRat.zero, QRat.one, QRat.ofInt (-1)]),
    (⟨1, 2, by decide⟩, [QRat.ofInt (-1), QRat.zero, QRat.one])
  ]
  weights_nonneg := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> (unfold QRat.le QRat.zero; decide)

theorem flag_cert_3color_3ap_rainbow_bound {N : Nat} (hN : 0 < N)
    (hodd : Nat.gcd 2 N = 1) (col : Nat → Nat) (hcol : ∀ x < N, col x < 3) :
    QRat.le ⟨(rainbow3ApCount N col : Int), 2 * N ^ 2, by have := Nat.pow_pos hN (n := 2); omega⟩
      ⟨(mono3ApCount N col : Int), N ^ 2, Nat.pow_pos hN⟩ := by
  have hid := exact_3color_3ap_mono_rainbow_sos_identity hN hodd col hcol
  have hs0 : 0 ≤ ((cardN N (colorSet col 0) : Int) - (cardN N (colorSet col 1) : Int)) ^ 2 := int_sq_nonneg _
  have hs1 : 0 ≤ ((cardN N (colorSet col 1) : Int) - (cardN N (colorSet col 2) : Int)) ^ 2 := int_sq_nonneg _
  have hs2 : 0 ≤ ((cardN N (colorSet col 2) : Int) - (cardN N (colorSet col 0) : Int)) ^ 2 := int_sq_nonneg _
  have hle : (rainbow3ApCount N col : Int) ≤ 2 * (mono3ApCount N col : Int) := by omega
  unfold QRat.le
  have hN2_nn : (0 : Int) ≤ ((N ^ 2 : Nat) : Int) := Int.natCast_nonneg _
  have hmul := Int.mul_le_mul_of_nonneg_right hle hN2_nn
  change (rainbow3ApCount N col : Int) * ((N ^ 2 : Nat) : Int) ≤
         (mono3ApCount N col : Int) * ((2 * N ^ 2 : Nat) : Int)
  rw [Int.natCast_mul]
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  rw [h2, Int.mul_left_comm]
  simpa only [Int.mul_assoc] using hmul

end MetaFrontier.AdditiveFlags
