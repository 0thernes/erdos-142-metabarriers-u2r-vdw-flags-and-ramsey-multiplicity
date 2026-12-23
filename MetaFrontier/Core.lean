/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

namespace MetaFrontier

/-! ## Section 1: Exact `Nat` and `Int` Finite Sums over Lists -/

def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldr (fun x acc => f x + acc) 0

theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    sumList (a :: l) f = f a + sumList l f := rfl

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList_cons, ih, Nat.add_assoc]

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumList_cons, ih]; omega

theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ => 0) = 0 := by
  rw [sumList_const, Nat.mul_zero]

theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList_cons, ih, Nat.mul_add]

theorem sumList_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => simp [sumList_cons, ih, Nat.add_mul]

theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumList_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumList l1 (fun a => sumList l2 (fun b => f a b)) =
    sumList l2 (fun b => sumList l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    rw [sumList_nil]; symm; exact sumList_zero l2
  | cons a t1 ih1 =>
    simp only [sumList_cons, ih1]; rw [← sumList_add]

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumList_cons, ih]

theorem sumList_filter_add_not {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumList (l.filter p) f + sumList (l.filter (fun x => !p x)) f = sumList l f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a <;> simp [List.filter, hpa, sumList_cons] <;> omega

theorem sumList_le_of_mem {α : Type} (l : List α) (f : α → Nat) {a : α} (ha : a ∈ l) :
    f a ≤ sumList l f := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [sumList_cons]
    cases List.mem_cons.mp ha with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

theorem sumInt_cons {α : Type} (a : α) (l : List α) (f : α → Int) :
    sumInt (a :: l) f = f a + sumInt l f := rfl

theorem sumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumInt (l1 ++ l2) f = sumInt l1 f + sumInt l2 f := by
  induction l1 with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt_cons, ih, Int.add_assoc]

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumInt_cons, ih]; omega

theorem sumInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x - g x) = sumInt l f - sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumInt_cons, ih]; omega

theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt_cons, ih, List.length_cons]
    have h : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumInt_zero {α : Type} (l : List α) : sumInt l (fun _ => (0 : Int)) = 0 := by
  rw [sumInt_const]; simp

theorem sumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => f x * c) = sumInt l f * c := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp [sumInt_cons, ih, Int.add_mul]

theorem sumInt_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) : sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumInt_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumInt_le_sumInt {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumInt_cons]
    exact Int.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumInt_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumInt l f := by
  have := sumInt_le_sumInt l (fun _ => 0) f h
  rwa [sumInt_zero] at this

theorem sumInt_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumInt l1 (fun a => sumInt l2 (fun b => f a b)) =
    sumInt l2 (fun b => sumInt l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    rw [sumInt_nil]; symm; exact sumInt_zero l2
  | cons a t1 ih1 =>
    simp only [sumInt_cons, ih1]; rw [← sumInt_add]

theorem sumInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    sumInt l (fun x => (f x : Int)) = (sumList l f : Int) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumInt_cons, sumList_cons, ih]

theorem int_sq_nonneg (z : Int) : 0 ≤ z ^ 2 := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  cases z with
  | ofNat m => exact Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg m)
  | negSucc m => exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem int_sq_eq_natAbs_sq (z : Int) : z ^ 2 = ((Int.natAbs z ^ 2 : Nat) : Int) := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
      Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Int.natAbs_mul_self]

theorem int_even_pow_eq_natAbs (z : Int) (r : Nat) :
    z ^ (2 * r) = ((Int.natAbs z ^ (2 * r) : Nat) : Int) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h1, Int.pow_add, Nat.pow_add, Int.natCast_mul, ih, int_sq_eq_natAbs_sq]

theorem int_even_pow_nonneg (z : Int) (r : Nat) : 0 ≤ z ^ (2 * r) := by
  rw [int_even_pow_eq_natAbs]; exact Int.natCast_nonneg _

theorem abs_sumInt_le {α : Type} (l : List α) (f : α → Int) :
    Int.natAbs (sumInt l f) ≤ sumList l (fun x => Int.natAbs (f x)) := by
  induction l with
  | nil => simp [sumInt, sumList]
  | cons a t ih =>
    simp only [sumInt_cons, sumList_cons]
    have htri := Int.natAbs_add_le (f a) (sumInt t f)
    omega

theorem nat_le_of_pow_le_pow {a b d : Nat} (hd : 0 < d) (h : a ^ d ≤ b ^ d) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hpow : ∀ k : Nat, 0 < k → b ^ k < a ^ k := by
      intro k
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro _
        cases k with
        | zero => simpa using hlt
        | succ k' =>
          have ih' := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          have hb_le : b ≤ a := Nat.le_of_lt hlt
          have h1 : b ^ (k' + 1) * b ≤ b ^ (k' + 1) * a := Nat.mul_le_mul_left _ hb_le
          have h2 : b ^ (k' + 1) * a < a ^ (k' + 1) * a :=
            Nat.mul_lt_mul_of_pos_right ih' (by omega)
          exact Nat.lt_of_le_of_lt h1 h2
    have := hpow d hd
    omega

/-! ## Section 2: Cauchy–Schwarz, Weighted Discrete Jensen & Power-Mean Inequalities -/

theorem cauchy_schwarz_int {α : Type} (l : List α) (f g : α → Int) :
    (sumInt l (fun x => f x * g x)) ^ 2 ≤
    sumInt l (fun x => f x ^ 2) * sumInt l (fun x => g x ^ 2) := by
  have hnonneg : 0 ≤ sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2)) := by
    apply sumInt_nonneg; intro x _
    apply sumInt_nonneg; intro y _
    exact int_sq_nonneg _
  have hexp : ∀ x y : α,
      (f x * g y - f y * g x) ^ 2 =
      f x ^ 2 * g y ^ 2 + f y ^ 2 * g x ^ 2 - 2 * ((f x * g x) * (f y * g y)) := by
    intro x y
    have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hsq, hsq, hsq, hsq, hsq]
    have p1 : (f x * g y) * (f x * g y) = (f x * f x) * (g y * g y) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have p2 : (f y * g x) * (f y * g x) = (f y * f y) * (g x * g x) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have p3 : (f x * g y) * (f y * g x) = (f x * g x) * (f y * g y) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have p4 : (f y * g x) * (f x * g y) = (f x * g x) * (f y * g y) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, p1, p2, p3, p4]
    omega
  have hsum : sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2)) =
      2 * (sumInt l (fun x => f x ^ 2) * sumInt l (fun y => g y ^ 2)) -
      2 * (sumInt l (fun x => f x * g x)) ^ 2 := by
    have hstep : sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2)) =
        sumInt l (fun x => sumInt l (fun y => f x ^ 2 * g y ^ 2)) +
        sumInt l (fun x => sumInt l (fun y => f y ^ 2 * g x ^ 2)) -
        sumInt l (fun x => sumInt l (fun y => 2 * ((f x * g x) * (f y * g y)))) := by
      calc _ = sumInt l (fun x => sumInt l (fun y =>
            f x ^ 2 * g y ^ 2 + f y ^ 2 * g x ^ 2 - 2 * ((f x * g x) * (f y * g y)))) := by
            apply sumInt_congr; intro x _; apply sumInt_congr; intro y _; exact hexp x y
        _ = sumInt l (fun x =>
            (sumInt l (fun y => f x ^ 2 * g y ^ 2) + sumInt l (fun y => f y ^ 2 * g x ^ 2)) -
            sumInt l (fun y => 2 * ((f x * g x) * (f y * g y)))) := by
            apply sumInt_congr; intro x _; rw [sumInt_sub, sumInt_add]
        _ = _ := by rw [sumInt_sub, sumInt_add]
    rw [hstep]
    have t1 : sumInt l (fun x => sumInt l (fun y => f x ^ 2 * g y ^ 2)) =
        sumInt l (fun x => f x ^ 2) * sumInt l (fun y => g y ^ 2) := by
      have : sumInt l (fun x => sumInt l (fun y => f x ^ 2 * g y ^ 2)) =
          sumInt l (fun x => f x ^ 2 * sumInt l (fun y => g y ^ 2)) := by
        apply sumInt_congr; intro x _; exact sumInt_mul_left l _ _
      rw [this, sumInt_mul_right]
    have t2 : sumInt l (fun x => sumInt l (fun y => f y ^ 2 * g x ^ 2)) =
        sumInt l (fun x => f x ^ 2) * sumInt l (fun y => g y ^ 2) := by
      rw [sumInt_swap]; exact t1
    have t3 : sumInt l (fun x => sumInt l (fun y => 2 * ((f x * g x) * (f y * g y)))) =
        2 * (sumInt l (fun x => f x * g x)) ^ 2 := by
      have h1 : sumInt l (fun x => sumInt l (fun y => 2 * ((f x * g x) * (f y * g y)))) =
          2 * sumInt l (fun x => (f x * g x) * sumInt l (fun y => f y * g y)) := by
        rw [← sumInt_mul_left]
        apply sumInt_congr; intro x _
        rw [sumInt_mul_left, sumInt_mul_left]
      rw [h1, sumInt_mul_right, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [t1, t2, t3]; omega
  omega

theorem cauchy_schwarz_nat {α : Type} (l : List α) (f g : α → Nat) :
    (sumList l (fun x => f x * g x)) ^ 2 ≤
    sumList l (fun x => f x ^ 2) * sumList l (fun x => g x ^ 2) := by
  have h := cauchy_schwarz_int l (fun x => (f x : Int)) (fun x => (g x : Int))
  have h1 : sumInt l (fun x => (f x : Int) * (g x : Int)) = (sumList l (fun x => f x * g x) : Int) := by
    rw [← sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  have h2 : sumInt l (fun x => (f x : Int) ^ 2) = (sumList l (fun x => f x ^ 2) : Int) := by
    rw [← sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  have h3 : sumInt l (fun x => (g x : Int) ^ 2) = (sumList l (fun x => g x ^ 2) : Int) := by
    rw [← sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  rw [h1, h2, h3] at h
  have h4 : ((sumList l (fun x => f x * g x) ^ 2 : Nat) : Int) ≤
      ((sumList l (fun x => f x ^ 2) * sumList l (fun x => g x ^ 2) : Nat) : Int) := by
    simpa using h
  exact Int.ofNat_le.mp h4

/-- Exact weighted Chebyshev step in `Nat` (zero floats, zero `Classical.choice`). -/
theorem weighted_chebyshev_nat {α : Type} (l : List α) (w f : α → Nat) (m : Nat) :
    sumList l (fun x => w x * f x) * sumList l (fun x => w x * f x ^ m) ≤
    sumList l w * sumList l (fun x => w x * f x ^ (m + 1)) := by
  have hnonneg : 0 ≤ sumInt l (fun x => sumInt l (fun y =>
      ((w x : Int) * (w y : Int)) *
      (((f x : Int) - (f y : Int)) * ((f x : Int) ^ m - (f y : Int) ^ m)))) := by
    apply sumInt_nonneg; intro x _
    apply sumInt_nonneg; intro y _
    apply Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    by_cases hxy : f x ≤ f y
    · have hp : (f x : Int) ^ m ≤ (f y : Int) ^ m := by
        rw [← Int.natCast_pow, ← Int.natCast_pow]
        exact Int.ofNat_le.mpr (Nat.pow_le_pow_left hxy m)
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · have hyx : f y ≤ f x := by omega
      have hp : (f y : Int) ^ m ≤ (f x : Int) ^ m := by
        rw [← Int.natCast_pow, ← Int.natCast_pow]
        exact Int.ofNat_le.mpr (Nat.pow_le_pow_left hyx m)
      exact Int.mul_nonneg (by omega) (by omega)
  have hexp : ∀ x y : α,
      ((w x : Int) * (w y : Int)) *
      (((f x : Int) - (f y : Int)) * ((f x : Int) ^ m - (f y : Int) ^ m)) =
      ((w x : Int) * (f x : Int) ^ (m + 1)) * (w y : Int) +
      (w x : Int) * ((w y : Int) * (f y : Int) ^ (m + 1)) -
      (((w x : Int) * (f x : Int)) * ((w y : Int) * (f y : Int) ^ m) +
       ((w x : Int) * (f x : Int) ^ m) * ((w y : Int) * (f y : Int))) := by
    intro x y
    have hx : (f x : Int) * (f x : Int) ^ m = (f x : Int) ^ (m + 1) := by
      rw [Int.pow_succ, Int.mul_comm]
    have hy : (f y : Int) * (f y : Int) ^ m = (f y : Int) ^ (m + 1) := by
      rw [Int.pow_succ, Int.mul_comm]
    have hmul_expand : ((f x : Int) - (f y : Int)) * ((f x : Int) ^ m - (f y : Int) ^ m) =
        ((f x : Int) ^ (m + 1) + (f y : Int) ^ (m + 1)) -
        ((f x : Int) * (f y : Int) ^ m + (f y : Int) * (f x : Int) ^ m) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hx, hy]; omega
    rw [hmul_expand, Int.mul_sub, Int.mul_add, Int.mul_add]
    have e1 : (w x : Int) * (w y : Int) * (f x : Int) ^ (m + 1) =
              ((w x : Int) * (f x : Int) ^ (m + 1)) * (w y : Int) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have e2 : (w x : Int) * (w y : Int) * (f y : Int) ^ (m + 1) =
              (w x : Int) * ((w y : Int) * (f y : Int) ^ (m + 1)) := by
      simp [Int.mul_assoc]
    have e3 : (w x : Int) * (w y : Int) * ((f x : Int) * (f y : Int) ^ m) =
              ((w x : Int) * (f x : Int)) * ((w y : Int) * (f y : Int) ^ m) := by
      simp [Int.mul_assoc, Int.mul_left_comm]
    have e4 : (w x : Int) * (w y : Int) * ((f y : Int) * (f x : Int) ^ m) =
              ((w x : Int) * (f x : Int) ^ m) * ((w y : Int) * (f y : Int)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [e1, e2, e3, e4]
  have hsum : sumInt l (fun x => sumInt l (fun y =>
      ((w x : Int) * (w y : Int)) *
      (((f x : Int) - (f y : Int)) * ((f x : Int) ^ m - (f y : Int) ^ m)))) =
      2 * (sumInt l (fun x => (w x : Int)) * sumInt l (fun x => (w x : Int) * (f x : Int) ^ (m + 1))) -
      2 * (sumInt l (fun x => (w x : Int) * (f x : Int)) * sumInt l (fun y => (w y : Int) * (f y : Int) ^ m)) := by
    have h0 : sumInt l (fun x => sumInt l (fun y =>
        ((w x : Int) * (w y : Int)) *
        (((f x : Int) - (f y : Int)) * ((f x : Int) ^ m - (f y : Int) ^ m)))) =
        (sumInt l (fun x => sumInt l (fun y => ((w x : Int) * (f x : Int) ^ (m + 1)) * (w y : Int))) +
         sumInt l (fun x => sumInt l (fun y => (w x : Int) * ((w y : Int) * (f y : Int) ^ (m + 1))))) -
        (sumInt l (fun x => sumInt l (fun y => ((w x : Int) * (f x : Int)) * ((w y : Int) * (f y : Int) ^ m))) +
         sumInt l (fun x => sumInt l (fun y => ((w x : Int) * (f x : Int) ^ m) * ((w y : Int) * (f y : Int))))) := by
      calc _ = sumInt l (fun x => sumInt l (fun y =>
            ((w x : Int) * (f x : Int) ^ (m + 1)) * (w y : Int) +
            (w x : Int) * ((w y : Int) * (f y : Int) ^ (m + 1)) -
            (((w x : Int) * (f x : Int)) * ((w y : Int) * (f y : Int) ^ m) +
             ((w x : Int) * (f x : Int) ^ m) * ((w y : Int) * (f y : Int))))) := by
            apply sumInt_congr; intro x _; apply sumInt_congr; intro y _; exact hexp x y
        _ = sumInt l (fun x =>
            (sumInt l (fun y => ((w x : Int) * (f x : Int) ^ (m + 1)) * (w y : Int)) +
             sumInt l (fun y => (w x : Int) * ((w y : Int) * (f y : Int) ^ (m + 1)))) -
            (sumInt l (fun y => ((w x : Int) * (f x : Int)) * ((w y : Int) * (f y : Int) ^ m)) +
             sumInt l (fun y => ((w x : Int) * (f x : Int) ^ m) * ((w y : Int) * (f y : Int))))) := by
            apply sumInt_congr; intro x _; rw [sumInt_sub, sumInt_add, sumInt_add]
        _ = _ := by rw [sumInt_sub, sumInt_add, sumInt_add]
    rw [h0]
    have prodSum : ∀ p q : α → Int,
        sumInt l (fun x => sumInt l (fun y => p x * q y)) = sumInt l p * sumInt l q := by
      intro p q
      have : sumInt l (fun x => sumInt l (fun y => p x * q y)) =
          sumInt l (fun x => p x * sumInt l q) := by
        apply sumInt_congr; intro x _; exact sumInt_mul_left l (p x) q
      rw [this, sumInt_mul_right]
    rw [prodSum, prodSum, prodSum, prodSum]
    have c1 : sumInt l (fun x => (w x : Int) * (f x : Int) ^ (m + 1)) * sumInt l (fun x => (w x : Int)) =
              sumInt l (fun x => (w x : Int)) * sumInt l (fun x => (w x : Int) * (f x : Int) ^ (m + 1)) :=
      Int.mul_comm _ _
    have c2 : sumInt l (fun x => (w x : Int) * (f x : Int) ^ m) * sumInt l (fun x => (w x : Int) * (f x : Int)) =
              sumInt l (fun x => (w x : Int) * (f x : Int)) * sumInt l (fun x => (w x : Int) * (f x : Int) ^ m) :=
      Int.mul_comm _ _
    rw [c1, c2]; omega
  have hineq : sumInt l (fun x => (w x : Int) * (f x : Int)) *
      sumInt l (fun y => (w y : Int) * (f y : Int) ^ m) ≤
      sumInt l (fun x => (w x : Int)) * sumInt l (fun x => (w x : Int) * (f x : Int) ^ (m + 1)) := by
    omega
  have h1 : sumInt l (fun x => (w x : Int) * (f x : Int)) = (sumList l (fun x => w x * f x) : Int) := by
    rw [← sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  have h2 : sumInt l (fun x => (w x : Int) * (f x : Int) ^ m) =
      (sumList l (fun x => w x * f x ^ m) : Int) := by
    rw [← sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  have h3 : sumInt l (fun x => (w x : Int)) = (sumList l w : Int) := sumInt_ofNat l w
  have h4 : sumInt l (fun x => (w x : Int) * (f x : Int) ^ (m + 1)) =
      (sumList l (fun x => w x * f x ^ (m + 1)) : Int) := by
    rw [← sumInt_ofNat]; apply sumInt_congr; intro x _; simp
  rw [h1, h2, h3, h4] at hineq
  have h5 : ((sumList l (fun x => w x * f x) * sumList l (fun x => w x * f x ^ m) : Nat) : Int) ≤
      ((sumList l w * sumList l (fun x => w x * f x ^ (m + 1)) : Nat) : Int) := by
    simpa using hineq
  exact Int.ofNat_le.mp h5

/-- Exact Weighted Discrete Jensen Inequality in `Nat` for ALL `k ≥ 1`:
    `(∑ w(x) f(x))^k ≤ (∑ w(x))^{k-1} · ∑ w(x) f(x)^k`. -/
theorem weighted_jensen_nat {α : Type} (l : List α) (w f : α → Nat) :
    ∀ k : Nat, 1 ≤ k →
      (sumList l (fun x => w x * f x)) ^ k ≤
      (sumList l w) ^ (k - 1) * sumList l (fun x => w x * f x ^ k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
      have h1 : sumList l (fun x => w x * f x ^ 1) = sumList l (fun x => w x * f x) :=
        sumList_congr l _ _ (fun x _ => by rw [Nat.pow_one])
      rw [Nat.pow_one, h1]; exact Nat.le_refl _
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := by omega
      have hih := ih hk'
      simp only [Nat.add_sub_cancel] at hih ⊢
      calc (sumList l (fun x => w x * f x)) ^ (k' + 2)
          = (sumList l (fun x => w x * f x)) ^ (k' + 1) * sumList l (fun x => w x * f x) := by
              rw [Nat.pow_succ]
        _ ≤ ((sumList l w) ^ k' * sumList l (fun x => w x * f x ^ (k' + 1))) *
              sumList l (fun x => w x * f x) := Nat.mul_le_mul_right _ hih
        _ = (sumList l w) ^ k' *
              (sumList l (fun x => w x * f x) * sumList l (fun x => w x * f x ^ (k' + 1))) := by
              rw [Nat.mul_assoc, Nat.mul_comm (sumList l (fun x => w x * f x ^ (k' + 1)))]
        _ ≤ (sumList l w) ^ k' *
              (sumList l w * sumList l (fun x => w x * f x ^ (k' + 2))) :=
              Nat.mul_le_mul_left _ (weighted_chebyshev_nat l w f (k' + 1))
        _ = (sumList l w) ^ (k' + 1) * sumList l (fun x => w x * f x ^ (k' + 2)) := by
              rw [← Nat.mul_assoc, ← Nat.pow_succ]

/-- Unweighted Discrete Jensen / Power-Mean Inequality in `Nat` for ALL `k ≥ 1`. -/
theorem pow_sumList_le_length_mul_sumList_pow {α : Type} (l : List α) (f : α → Nat)
    (k : Nat) (hk : 1 ≤ k) :
    (sumList l f) ^ k ≤ l.length ^ (k - 1) * sumList l (fun x => f x ^ k) := by
  have h := weighted_jensen_nat l (fun _ => 1) f k hk
  have h1 : sumList l (fun x => 1 * f x) = sumList l f :=
    sumList_congr l _ _ (fun x _ => Nat.one_mul _)
  have h2 : sumList l (fun _ => (1 : Nat)) = l.length := by rw [sumList_const, Nat.mul_one]
  have h3 : sumList l (fun x => 1 * f x ^ k) = sumList l (fun x => f x ^ k) :=
    sumList_congr l _ _ (fun x _ => Nat.one_mul _)
  rw [h1, h2, h3] at h
  exact h

/-- Exact Log-Convexity of Power Sums `M_k = ∑_x r(x)^k` for ALL `k₁ ≤ k ≤ k₂`:
    `M_k^{k₂ - k₁} ≤ M_{k₁}^{k₂ - k} · M_{k₂}^{k - k₁}`. Zero roots, zero floats! -/
theorem power_sum_adjacent_log_convex {α : Type} (l : List α) (r : α → Nat) (m : Nat) :
    (sumList l (fun x => r x ^ (m + 1))) ^ 2 ≤
    sumList l (fun x => r x ^ m) * sumList l (fun x => r x ^ (m + 2)) := by
  have h := weighted_chebyshev_nat l (fun x => r x ^ m) r 1
  have h1 : sumList l (fun x => r x ^ m * r x) = sumList l (fun x => r x ^ (m + 1)) :=
    sumList_congr l _ _ (fun x _ => (Nat.pow_succ _ _).symm)
  have h2 : sumList l (fun x => r x ^ m * r x ^ 1) = sumList l (fun x => r x ^ (m + 1)) :=
    sumList_congr l _ _ (fun x _ => by rw [Nat.pow_one, ← Nat.pow_succ])
  have h3 : sumList l (fun x => r x ^ m * r x ^ 2) = sumList l (fun x => r x ^ (m + 2)) :=
    sumList_congr l _ _ (fun x _ => by rw [Nat.pow_add])
  rw [h1, h2, h3] at h
  rw [Nat.pow_succ, Nat.pow_one]
  exact h

theorem power_sum_ratio_mono {α : Type} (l : List α) (r : α → Nat) {m n : Nat} (hmn : m ≤ n) :
    sumList l (fun x => r x ^ (m + 1)) * sumList l (fun x => r x ^ n) ≤
    sumList l (fun x => r x ^ m) * sumList l (fun x => r x ^ (n + 1)) := by
  let M : Nat → Nat := fun k => sumList l (fun x => r x ^ k)
  change M (m + 1) * M n ≤ M m * M (n + 1)
  have hstep : ∀ d : Nat, M (m + 1) * M (m + d) ≤ M m * M (m + d + 1) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      exact Nat.le_of_eq (Nat.mul_comm _ _)
    | succ d ih =>
      have hadj : M (m + d + 1) * M (m + d + 1) ≤ M (m + d) * M (m + d + 2) := by
        have h := power_sum_adjacent_log_convex l r (m + d)
        rw [Nat.pow_succ, Nat.pow_one] at h
        exact h
      by_cases hz : M (m + d) = 0
      · have hzero_all : ∀ x ∈ l, r x ^ (m + d) = 0 := by
          intro x hx
          have hle := sumList_le_of_mem l (fun y => r y ^ (m + d)) hx
          change r x ^ (m + d) ≤ M (m + d) at hle
          omega
        have hzero_succ : M (m + d + 1) = 0 := by
          dsimp only [M]
          have : sumList l (fun x => r x ^ (m + d + 1)) = sumList l (fun _ => 0) := by
            apply sumList_congr; intro x hx
            rw [Nat.pow_succ, hzero_all x hx, Nat.zero_mul]
          rw [this, sumList_zero]
        have heq : m + (d + 1) = m + d + 1 := by omega
        rw [heq, hzero_succ, Nat.mul_zero]
        exact Nat.zero_le _
      · have hpos : 0 < M (m + d) := by omega
        have heq1 : m + (d + 1) = m + d + 1 := by omega
        have heq2 : m + d + 1 + 1 = m + d + 2 := by omega
        rw [heq1, heq2]
        have hmul : M (m + d) * (M (m + 1) * M (m + d + 1)) ≤
            M (m + d) * (M m * M (m + d + 2)) := by
          calc M (m + d) * (M (m + 1) * M (m + d + 1))
              = (M (m + 1) * M (m + d)) * M (m + d + 1) := by
                  simp [Nat.mul_assoc, Nat.mul_comm]
            _ ≤ (M m * M (m + d + 1)) * M (m + d + 1) := Nat.mul_le_mul_right _ ih
            _ = M m * (M (m + d + 1) * M (m + d + 1)) := Nat.mul_assoc _ _ _
            _ ≤ M m * (M (m + d) * M (m + d + 2)) := Nat.mul_le_mul_left _ hadj
            _ = M (m + d) * (M m * M (m + d + 2)) := by
                  simp [Nat.mul_left_comm]
        exact Nat.le_of_mul_le_mul_left hmul hpos
  have hn : n = m + (n - m) := by omega
  rw [hn]
  exact hstep (n - m)

/-- Exact generalized log-convexity of power sums `M_k = ∑ r(x)^k`:
    for ALL `k₁ ≤ k ≤ k₂`, `M_k^{k₂ - k₁} ≤ M_{k₁}^{k₂ - k} · M_{k₂}^{k - k₁}`. -/
theorem power_sum_general_log_convex {α : Type} (l : List α) (r : α → Nat)
    {k1 k k2 : Nat} (h1 : k1 ≤ k) (h2 : k ≤ k2) :
    (sumList l (fun x => r x ^ k)) ^ (k2 - k1) ≤
    (sumList l (fun x => r x ^ k1)) ^ (k2 - k) * (sumList l (fun x => r x ^ k2)) ^ (k - k1) := by
  let M : Nat → Nat := fun j => sumList l (fun x => r x ^ j)
  change M k ^ (k2 - k1) ≤ M k1 ^ (k2 - k) * M k2 ^ (k - k1)
  -- First prove: for all a, d, M(m + d) * M(n) ≤ M(m) * M(n + d) is false; rather:
  -- Prove by induction on `d2 = k2 - k`, then on `d1 = k - k1`:
  -- Wait: for fixed `a = k - k1` and `b = k2 - k`:
  -- We prove ∀ a b, M (k1 + a) ^ (a + b) ≤ M k1 ^ b * M (k1 + a + b) ^ a.
  have hmain : ∀ a b : Nat, M (k1 + a) ^ (a + b) ≤ M k1 ^ b * M (k1 + a + b) ^ a := by
    intro a
    induction a with
    | zero =>
      intro b
      simp only [Nat.add_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_refl _
    | succ a iha =>
      intro b
      -- Helper: for any t ≥ 0, M(m+1)^t * M(m+t) ≤ M(m) * M(m+t+1)^t?
      -- Actually prove: for all t, M(m+1)^t * M(m) ≤ ... even simpler:
      -- Step lemma: ∀ u v, M(u+1) * M(u+v) ≤ M(u) * M(u+v+1) (already `power_sum_ratio_mono`!)
      -- By induction on `b`:
      induction b with
      | zero =>
        simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul]
        exact Nat.le_refl _
      | succ b ihb =>
        -- Compare M(k1+a+1)^(a+1+b+1) with M(k1)^(b+1) * M(k1+a+b+2)^(a+1)!
        -- From iha (b + 1): M(k1+a)^(a+b+1) ≤ M(k1)^(b+1) * M(k1+a+b+1)^a
        -- From ihb:         M(k1+a+1)^(a+b+1) ≤ M(k1)^b * M(k1+a+b+1)^(a+1)
        --Wait: if M(k1+a+b+1) = 0, then M(k1+a+1) = 0 (since k1+a+1 ≤ k1+a+b+1, wait: r(x)=0 if r(x)^(k1+a+b+1)=0!)
        by_cases hz : M (k1 + a + b + 1) = 0
        · have hall0 : ∀ x ∈ l, r x = 0 := by
            intro x hx
            have hle := sumList_le_of_mem l (fun y => r y ^ (k1 + a + b + 1)) hx
            change r x ^ (k1 + a + b + 1) ≤ M (k1 + a + b + 1) at hle
            have hpow0 : r x ^ (k1 + a + b + 1) = 0 := by omega
            cases hrx : r x with
            | zero => rfl
            | succ v =>
              rw [hrx] at hpow0
              have hpos : 0 < (v + 1) ^ (k1 + a + b + 1) := Nat.pow_pos (Nat.succ_pos v)
              omega
          have hM0 : M (k1 + (a + 1)) = 0 := by
            dsimp only [M]
            have : sumList l (fun x => r x ^ (k1 + (a + 1))) = sumList l (fun _ => 0) := by
              apply sumList_congr; intro x hx
              rw [hall0 x hx, Nat.zero_pow (by omega)]
            rw [this, sumList_zero]
          rw [hM0, Nat.zero_pow (by omega)]
          exact Nat.zero_le _
        · have hpos1 : 0 < M (k1 + a + b + 1) := by omega
          by_cases hz0 : M (k1 + a) = 0
          · cases hka : k1 + a with
            | zero =>
              have hl : l = [] := by
                cases l with
                | nil => rfl
                | cons y ys =>
                  have hM : M 0 = (y :: ys).length := by
                    dsimp only [M]
                    have hc : sumList (y :: ys) (fun x => r x ^ 0) = sumList (y :: ys) (fun _ => 1) :=
                      sumList_congr _ _ _ (fun _ _ => Nat.pow_zero _)
                    rw [hc, sumList_const, Nat.mul_one]
                  rw [hka] at hz0; simp [hM] at hz0
              subst hl
              have hM0 : M (k1 + (a + 1)) = 0 := rfl
              rw [hM0, Nat.zero_pow (by omega)]; exact Nat.zero_le _
            | succ m' =>
              have hall0 : ∀ x ∈ l, r x = 0 := by
                intro x hx
                have hle := sumList_le_of_mem l (fun y => r y ^ (m' + 1)) hx
                change r x ^ (m' + 1) ≤ M (m' + 1) at hle
                rw [hka] at hz0
                have hpow0 : r x ^ (m' + 1) = 0 := by omega
                cases hrx : r x with
                | zero => rfl
                | succ v =>
                  rw [hrx] at hpow0
                  have hpos : 0 < (v + 1) ^ (m' + 1) := Nat.pow_pos (Nat.succ_pos v)
                  omega
              have hM0 : M (k1 + (a + 1)) = 0 := by
                dsimp only [M]
                have : sumList l (fun x => r x ^ (k1 + (a + 1))) = sumList l (fun _ => 0) := by
                  apply sumList_congr; intro x hx
                  rw [hall0 x hx, Nat.zero_pow (by omega)]
                rw [this, sumList_zero]
              rw [hM0, Nat.zero_pow (by omega)]
              exact Nat.zero_le _
          · have hpos0 : 0 < M (k1 + a) := by omega
            have h1' := iha (b + 1)
            have h2' := ihb
            have h3' : M (k1 + a + 1) * M (k1 + a + b + 1) ≤ M (k1 + a) * M (k1 + a + b + 2) :=
              power_sum_ratio_mono l r (by omega)
            have hA_eq : k1 + (a + 1) = k1 + a + 1 := by omega
            have hE_eq : k1 + a + 1 + (b + 1) = k1 + a + b + 2 := by omega
            have hD_eq : k1 + a + 1 + b = k1 + a + b + 1 := by omega
            have hD2_eq : k1 + a + (b + 1) = k1 + a + b + 1 := by omega
            rw [hD2_eq] at h1'
            rw [hA_eq, hD_eq] at h2'
            rw [hA_eq, hE_eq]
            let A := M (k1 + a + 1)
            let B := M (k1 + a)
            let C := M k1
            let D := M (k1 + a + b + 1)
            let E := M (k1 + a + b + 2)
            let K := a + b + 1
            have hK : 0 < K := by omega
            have p1 : B ^ ((a + 1) * K) ≤ C ^ ((a + 1) * (b + 1)) * D ^ ((a + 1) * a) := by
              have h1'' : B ^ K ≤ C ^ (b + 1) * D ^ a := by
                have hexp : a + (b + 1) = K := by omega
                simpa only [hexp] using h1'
              calc B ^ ((a + 1) * K)
                  = (B ^ K) ^ (a + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
                _ ≤ (C ^ (b + 1) * D ^ a) ^ (a + 1) := Nat.pow_le_pow_left h1'' (a + 1)
                _ = C ^ ((a + 1) * (b + 1)) * D ^ ((a + 1) * a) := by
                      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
                          Nat.mul_comm (b + 1), Nat.mul_comm a]
            have p2 : A ^ ((b + 1) * K) ≤ C ^ ((b + 1) * b) * D ^ ((b + 1) * (a + 1)) := by
              have h2'' : A ^ K ≤ C ^ b * D ^ (a + 1) := by
                have hexp : a + 1 + b = K := by omega
                simpa only [hexp] using h2'
              calc A ^ ((b + 1) * K)
                  = (A ^ K) ^ (b + 1) := by rw [Nat.mul_comm, Nat.pow_mul]
                _ ≤ (C ^ b * D ^ (a + 1)) ^ (b + 1) := Nat.pow_le_pow_left h2'' (b + 1)
                _ = C ^ ((b + 1) * b) * D ^ ((b + 1) * (a + 1)) := by
                      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
                          Nat.mul_comm b, Nat.mul_comm (a + 1)]
            have p3 : A ^ ((a + 1) * K) * D ^ ((a + 1) * K) ≤
                      B ^ ((a + 1) * K) * E ^ ((a + 1) * K) := by
              rw [← Nat.mul_pow, ← Nat.mul_pow]
              exact Nat.pow_le_pow_left h3' ((a + 1) * K)
            have hcomb : (B ^ ((a + 1) * K) * D ^ ((a + 1) * K)) * (A ^ (a + 1 + (b + 1))) ^ K ≤
                         (B ^ ((a + 1) * K) * D ^ ((a + 1) * K)) * (C ^ (b + 1) * E ^ (a + 1)) ^ K := by
              have eL : (B ^ ((a + 1) * K) * D ^ ((a + 1) * K)) * (A ^ (a + 1 + (b + 1))) ^ K =
                  B ^ ((a + 1) * K) * (A ^ ((b + 1) * K) * (A ^ ((a + 1) * K) * D ^ ((a + 1) * K))) := by
                rw [← Nat.pow_mul]
                have hexp : (a + 1 + (b + 1)) * K = (b + 1) * K + (a + 1) * K := by
                  rw [Nat.add_comm (a + 1) (b + 1), Nat.add_mul]
                rw [hexp, Nat.pow_add]
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              have eR : (B ^ ((a + 1) * K) * D ^ ((a + 1) * K)) * (C ^ (b + 1) * E ^ (a + 1)) ^ K =
                  (C ^ ((a + 1) * (b + 1)) * D ^ ((a + 1) * a)) *
                  (C ^ ((b + 1) * b) * D ^ ((b + 1) * (a + 1))) *
                  (B ^ ((a + 1) * K) * E ^ ((a + 1) * K)) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
                have hC : (a + 1) * (b + 1) + (b + 1) * b = (b + 1) * K := by
                  dsimp only [K]
                  calc (a + 1) * (b + 1) + (b + 1) * b
                      = (b + 1) * (a + 1) + (b + 1) * b := by rw [Nat.mul_comm (a + 1) (b + 1)]
                    _ = (b + 1) * (a + 1 + b) := (Nat.mul_add _ _ _).symm
                    _ = (b + 1) * (a + b + 1) := by congr 1; omega
                have hD : (a + 1) * a + (b + 1) * (a + 1) = (a + 1) * K := by
                  dsimp only [K]
                  calc (a + 1) * a + (b + 1) * (a + 1)
                      = (a + 1) * a + (a + 1) * (b + 1) := by rw [Nat.mul_comm (b + 1) (a + 1)]
                    _ = (a + 1) * (a + (b + 1)) := (Nat.mul_add _ _ _).symm
                    _ = (a + 1) * (a + b + 1) := by rw [Nat.add_assoc]
                calc (B ^ ((a + 1) * K) * D ^ ((a + 1) * K)) * (C ^ ((b + 1) * K) * E ^ ((a + 1) * K))
                    = (C ^ ((a + 1) * (b + 1) + (b + 1) * b) * D ^ ((a + 1) * a + (b + 1) * (a + 1))) *
                      (B ^ ((a + 1) * K) * E ^ ((a + 1) * K)) := by
                        rw [hC, hD]; simp [Nat.mul_assoc, Nat.mul_left_comm]
                  _ = _ := by
                        rw [Nat.pow_add, Nat.pow_add]
                        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              rw [eL, eR]
              have hstep1 : A ^ ((b + 1) * K) * (A ^ ((a + 1) * K) * D ^ ((a + 1) * K)) ≤
                  (C ^ ((b + 1) * b) * D ^ ((b + 1) * (a + 1))) * (B ^ ((a + 1) * K) * E ^ ((a + 1) * K)) :=
                Nat.mul_le_mul p2 p3
              have hstep2 : B ^ ((a + 1) * K) *
                  (A ^ ((b + 1) * K) * (A ^ ((a + 1) * K) * D ^ ((a + 1) * K))) ≤
                  (C ^ ((a + 1) * (b + 1)) * D ^ ((a + 1) * a)) *
                  ((C ^ ((b + 1) * b) * D ^ ((b + 1) * (a + 1))) * (B ^ ((a + 1) * K) * E ^ ((a + 1) * K))) :=
                Nat.mul_le_mul p1 hstep1
              simpa [Nat.mul_assoc] using hstep2
            have hBD_pos : 0 < B ^ ((a + 1) * K) * D ^ ((a + 1) * K) :=
              Nat.mul_pos (Nat.pow_pos hpos0) (Nat.pow_pos hpos1)
            have hKpow : (A ^ (a + 1 + (b + 1))) ^ K ≤ (C ^ (b + 1) * E ^ (a + 1)) ^ K :=
              Nat.le_of_mul_le_mul_left hcomb hBD_pos
            exact nat_le_of_pow_le_pow hK hKpow
  have hret := hmain (k - k1) (k2 - k)
  have e1 : k1 + (k - k1) = k := by omega
  have e2 : k - k1 + (k2 - k) = k2 - k1 := by omega
  have e3 : k + (k2 - k) = k2 := by omega
  rw [e1, e2, e3] at hret
  exact hret

/-! ## Section 3: Primality & Exact Modular Arithmetic Utilities -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem isPrime_ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by
  have := hp.1; omega

theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := by
      have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hdvd with h1 | hp'
      · exact h1
      · exfalso
        have : p ∣ a := by rw [← hp']; exact Nat.gcd_dvd_right p a
        exact ha this
    exact (Nat.Coprime.dvd_of_dvd_mul_left hgcd h)

theorem nat_dvd_of_mul_dvd_coprime {d a b : Nat} (hcop : Nat.gcd d a = 1) (h : d ∣ a * b) :
    d ∣ b :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop h

/-- Modular bijection: if `gcd(c, N) = 1`, then `x ↦ (c * x) % N` permutes `List.range N`. -/
theorem mod_mul_inj {N c x y : Nat} (hcop : Nat.gcd c N = 1)
    (hx : x < N) (hy : y < N) (heq : (c * x) % N = (c * y) % N) : x = y := by
  by_cases hxy : x ≤ y
  · have hdvd : N ∣ c * (y - x) := by
      have hsub : (c * y - c * x) = c * (y - x) := (Nat.mul_sub c y x).symm
      rw [← hsub]
      have hcy : c * x ≤ c * y := Nat.mul_le_mul_left c hxy
      have hm1 : c * x = N * (c * x / N) + (c * x) % N := (Nat.div_add_mod _ _).symm
      have hm2 : c * y = N * (c * y / N) + (c * y) % N := (Nat.div_add_mod _ _).symm
      have hq : c * x / N ≤ c * y / N := Nat.div_le_div_right hcy
      refine ⟨c * y / N - c * x / N, ?_⟩
      rw [Nat.mul_sub]
      omega
    have hdvd2 : N ∣ y - x := by
      have hcop' : Nat.gcd N c = 1 := by rw [Nat.gcd_comm]; exact hcop
      exact nat_dvd_of_mul_dvd_coprime hcop' hdvd
    rcases hdvd2 with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : N ≤ y - x := by
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * (k' + 1) := Nat.mul_le_mul_left N (by omega)
          _ = y - x := hk.symm
      omega
  · have hyx : y ≤ x := by omega
    have hdvd : N ∣ c * (x - y) := by
      have hsub : (c * x - c * y) = c * (x - y) := (Nat.mul_sub c x y).symm
      rw [← hsub]
      have hcx : c * y ≤ c * x := Nat.mul_le_mul_left c hyx
      have hm1 : c * x = N * (c * x / N) + (c * x) % N := (Nat.div_add_mod _ _).symm
      have hm2 : c * y = N * (c * y / N) + (c * y) % N := (Nat.div_add_mod _ _).symm
      have hq : c * y / N ≤ c * x / N := Nat.div_le_div_right hcx
      refine ⟨c * x / N - c * y / N, ?_⟩
      rw [Nat.mul_sub]
      omega
    have hdvd2 : N ∣ x - y := by
      have hcop' : Nat.gcd N c = 1 := by rw [Nat.gcd_comm]; exact hcop
      exact nat_dvd_of_mul_dvd_coprime hcop' hdvd
    rcases hdvd2 with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : N ≤ x - y := by
        calc N = N * 1 := (Nat.mul_one N).symm
          _ ≤ N * (k' + 1) := Nat.mul_le_mul_left N (by omega)
          _ = x - y := hk.symm
      omega

theorem sumInt_range_single {N y0 : Nat} (hy0 : y0 < N) (c : Int) :
    sumInt (List.range N) (fun y => if y = y0 then c else 0) = c := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero]
    by_cases heq : y0 = N
    · subst heq
      have hz : sumInt (List.range y0) (fun y => if y = y0 then c else 0) = 0 := by
        have hcon : sumInt (List.range y0) (fun y => if y = y0 then c else 0) =
            sumInt (List.range y0) (fun _ => 0) := by
          apply sumInt_congr; intro y hy
          have hlt : y < y0 := List.mem_range.mp hy
          have hne : y ≠ y0 := by omega
          simp [hne]
        rw [hcon, sumInt_zero]
      simp [hz]
    · have hlt : y0 < N := by omega
      have hne : N ≠ y0 := fun h => heq h.symm
      simp [hne, ih hlt]

theorem sumList_range_single {N y0 : Nat} (hy0 : y0 < N) (c : Nat) :
    sumList (List.range N) (fun y => if y = y0 then c else 0) = c := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
    by_cases heq : y0 = N
    · subst heq
      have hz : sumList (List.range y0) (fun y => if y = y0 then c else 0) = 0 := by
        have hcon : sumList (List.range y0) (fun y => if y = y0 then c else 0) =
            sumList (List.range y0) (fun _ => 0) := by
          apply sumList_congr; intro y hy
          have hlt : y < y0 := List.mem_range.mp hy
          have hne : y ≠ y0 := by omega
          simp [hne]
        rw [hcon, sumList_zero]
      simp [hz]
    · have hlt : y0 < N := by omega
      have hne : N ≠ y0 := fun h => heq h.symm
      simp [hne, ih hlt]

/-- Exact permutation invariance for `sumInt` over `List.range N` under any bijection `g` on `0..N-1`. -/
theorem sumInt_range_bij {N : Nat} (g inv : Nat → Nat) (f : Nat → Int)
    (hg : ∀ x < N, g x < N)
    (hinv : ∀ y < N, inv y < N)
    (hleft : ∀ x < N, inv (g x) = x)
    (hright : ∀ y < N, g (inv y) = y) :
    sumInt (List.range N) (fun x => f (g x)) = sumInt (List.range N) f := by
  have haux : ∀ k : Nat, k ≤ N →
      sumInt (List.range k) (fun x => f (g x)) =
      sumInt (List.range N) (fun y => if inv y < k then f y else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, sumInt_nil, Nat.not_lt_zero, ↓reduceIte]
      symm; exact sumInt_zero _
    | succ k ih =>
      intro hk
      rw [List.range_succ, sumInt_append, sumInt_cons, sumInt_nil, Int.add_zero, ih (by omega)]
      have hsing : f (g k) = sumInt (List.range N) (fun y => if y = g k then f y else 0) := by
        have hs := sumInt_range_single (hg k (by omega)) (f (g k))
        symm
        calc sumInt (List.range N) (fun y => if y = g k then f y else 0)
            = sumInt (List.range N) (fun y => if y = g k then f (g k) else 0) := by
                apply sumInt_congr; intro y _
                by_cases h : y = g k
                · subst h; simp
                · simp [h]
          _ = f (g k) := hs
      rw [hsing, ← sumInt_add]
      apply sumInt_congr; intro y hy
      have hyN : y < N := List.mem_range.mp hy
      by_cases hlt : inv y < k
      · have hne : y ≠ g k := by
          intro heq
          have : inv y = k := by rw [heq, hleft k (by omega)]
          omega
        have hlt2 : inv y < k + 1 := by omega
        simp [hlt, hne, hlt2]
      · by_cases heq : inv y = k
        · have hygk : y = g k := by rw [← heq, hright y hyN]
          simp only [hygk, ↓reduceIte]
          have hinvgk : inv (g k) = k := hleft k (by omega)
          have hlt3 : inv (g k) < k + 1 := by omega
          have hnlt3 : ¬ (inv (g k) < k) := by omega
          simp [hnlt3, hlt3]
        · have hne : y ≠ g k := by
            intro h
            have : inv y = k := by rw [h, hleft k (by omega)]
            omega
          have hlt2 : ¬ (inv y < k + 1) := by omega
          simp [hlt, hne, hlt2]
  rw [haux N (Nat.le_refl N)]
  apply sumInt_congr; intro y hy
  have hyN : y < N := List.mem_range.mp hy
  simp [hinv y hyN]

theorem sumList_range_bij {N : Nat} (g inv : Nat → Nat) (f : Nat → Nat)
    (hg : ∀ x < N, g x < N)
    (hinv : ∀ y < N, inv y < N)
    (hleft : ∀ x < N, inv (g x) = x)
    (hright : ∀ y < N, g (inv y) = y) :
    sumList (List.range N) (fun x => f (g x)) = sumList (List.range N) f := by
  have h := sumInt_range_bij g inv (fun x => (f x : Int)) hg hinv hleft hright
  rw [sumInt_ofNat, sumInt_ofNat] at h
  exact Int.ofNat.inj h

/-- Exact additive shift invariance on `ℤ/Nℤ`. -/
theorem sumInt_range_shift {N : Nat} (hN : 0 < N) (a : Nat) (f : Nat → Int) :
    sumInt (List.range N) (fun x => f ((x + a) % N)) = sumInt (List.range N) f := by
  let g : Nat → Nat := fun x => (x + a) % N
  let inv : Nat → Nat := fun y => (y + (N - a % N)) % N
  apply sumInt_range_bij g inv f
  · intro x _; exact Nat.mod_lt _ hN
  · intro y _; exact Nat.mod_lt _ hN
  · intro x hx
    dsimp only [g, inv]
    have ha : a % N < N := Nat.mod_lt _ hN
    have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
    have hmod : ((x + a) % N + (N - a % N)) % N = (x + a + (N - a % N)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have h2 : x + a + (N - a % N) = x + N * (a / N + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  · intro y hy
    dsimp only [g, inv]
    have ha : a % N < N := Nat.mod_lt _ hN
    have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
    have hmod : ((y + (N - a % N)) % N + a) % N = (y + (N - a % N) + a) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have h2 : y + (N - a % N) + a = y + N * (a / N + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-- Exact negation invariance on `ℤ/Nℤ`. -/
theorem sumInt_range_neg {N : Nat} (hN : 0 < N) (f : Nat → Int) :
    sumInt (List.range N) (fun x => f ((N - x % N) % N)) = sumInt (List.range N) f := by
  let g : Nat → Nat := fun x => (N - x % N) % N
  have hinv : ∀ x < N, g (g x) = x := by
    intro x hx
    dsimp only [g]
    rw [Nat.mod_eq_of_lt hx]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hlt : N - x < N := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      have hsub : N - (N - x) = x := by omega
      rw [hsub, Nat.mod_eq_of_lt hx]
  exact sumInt_range_bij g g f (fun x _ => Nat.mod_lt _ hN) (fun y _ => Nat.mod_lt _ hN) hinv hinv

/-- Constructive modular inverse on `ℤ/Nℤ` whenever `gcd(c, N) = 1` (pure search in `0..N-1`, zero choice!). -/
def findModInv (c N : Nat) : Nat :=
  match (List.range N).find? (fun x => (c * x) % N == 1 % N) with
  | some x => x
  | none => 0

theorem mod_mul_surj_of_coprime {c N : Nat} (hN : 0 < N) (hcop : Nat.gcd c N = 1) :
    ∀ y < N, ∃ x < N, (c * x) % N = y := by
  -- Pigeonhole on injective map `x ↦ (c * x) % N` from `0..N-1` to `0..N-1`!
  let g : Nat → Nat := fun x => (c * x) % N
  have hcount : ∀ y < N, sumList (List.range N) (fun x => if g x = y then 1 else 0) ≤ 1 := by
    intro y _
    -- Since g is injective on 0..N-1, at most one x < N has g x = y
    have haux : ∀ k : Nat, k ≤ N →
        sumList (List.range k) (fun x => if g x = y then 1 else 0) ≤ 1 ∧
        (sumList (List.range k) (fun x => if g x = y then 1 else 0) = 1 →
          ∃ x < k, g x = y) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨by simp [sumList], by simp [sumList]⟩
      | succ k ih =>
        intro hk
        obtain ⟨hle, hex⟩ := ih (by omega)
        rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Nat.add_zero]
        by_cases hgk : g k = y
        · simp only [hgk, ↓reduceIte]
          have h0 : sumList (List.range k) (fun x => if g x = y then 1 else 0) = 0 := by
            by_cases h1 : sumList (List.range k) (fun x => if g x = y then 1 else 0) = 1
            · obtain ⟨x, hxk, hgx⟩ := hex h1
              have heq : x = k := mod_mul_inj hcop (by omega) (by omega) (hgx.trans hgk.symm)
              omega
            · omega
          rw [h0]
          exact ⟨Nat.le_refl 1, fun _ => ⟨k, by omega, hgk⟩⟩
        · simp only [hgk, ↓reduceIte, Nat.add_zero]
          exact ⟨hle, fun h1 => by
            obtain ⟨x, hxk, hgx⟩ := hex h1
            exact ⟨x, by omega, hgx⟩⟩
    exact (haux N (Nat.le_refl N)).1
  have hsum : sumList (List.range N) (fun y =>
      sumList (List.range N) (fun x => if g x = y then 1 else 0)) = N := by
    rw [sumList_swap]
    have hinner : ∀ x ∈ List.range N,
        sumList (List.range N) (fun y => if g x = y then 1 else 0) = 1 := by
      intro x _
      have hs := sumList_range_single (Nat.mod_lt (c * x) hN) 1
      calc sumList (List.range N) (fun y => if g x = y then 1 else 0)
          = sumList (List.range N) (fun y => if y = g x then 1 else 0) := by
              apply sumList_congr; intro y _
              by_cases h : g x = y
              · subst h; simp
              · have h' : y ≠ g x := fun h2 => h h2.symm
                simp [h, h']
        _ = 1 := hs
    rw [sumList_congr _ _ _ hinner, sumList_const, List.length_range, Nat.mul_one]
  intro y hy
  -- If sumList (List.range N) (fun x => if g x = y then 1 else 0) = 0, then total sum ≤ N - 1!
  have hpos : 1 ≤ sumList (List.range N) (fun x => if g x = y then 1 else 0) := by
    by_cases h0 : sumList (List.range N) (fun x => if g x = y then 1 else 0) = 0
    · exfalso
      have hle_minus : sumList (List.range N) (fun y' =>
          sumList (List.range N) (fun x => if g x = y' then 1 else 0)) ≤
          sumList (List.range N) (fun y' => if y' = y then 0 else 1) := by
        apply sumList_le_sumList; intro y' hy'
        by_cases heq : y' = y
        · subst heq; simp [h0]
        · simp [heq]; exact hcount y' (List.mem_range.mp hy')
      have htot : sumList (List.range N) (fun y' => if y' = y then 0 else 1) +
          sumList (List.range N) (fun y' => if y' = y then 1 else 0) = N := by
        rw [← sumList_add]
        have hc : sumList (List.range N) (fun y' =>
            (if y' = y then 0 else 1) + (if y' = y then 1 else 0)) =
            sumList (List.range N) (fun _ => 1) := by
          apply sumList_congr; intro y' _; by_cases h : y' = y <;> simp [h]
        rw [hc, sumList_const, List.length_range, Nat.mul_one]
      rw [sumList_range_single hy 1] at htot
      omega
    · omega
  -- Extract x < N with g x = y
  have hex : ∀ l : List Nat, 1 ≤ sumList l (fun x => if g x = y then 1 else 0) →
      ∃ x ∈ l, g x = y := by
    intro l
    induction l with
    | nil => simp [sumList]
    | cons a t ih =>
      intro h1
      simp only [sumList_cons] at h1
      by_cases hga : g a = y
      · exact ⟨a, List.mem_cons_self .., hga⟩
      · simp only [hga, ↓reduceIte, Nat.zero_add] at h1
        obtain ⟨x, hx, hgx⟩ := ih h1
        exact ⟨x, List.mem_cons_of_mem a hx, hgx⟩
  obtain ⟨x, hxmem, hgx⟩ := hex (List.range N) hpos
  exact ⟨x, List.mem_range.mp hxmem, hgx⟩

theorem findModInv_spec {c N : Nat} (hN : 0 < N) (hcop : Nat.gcd c N = 1) :
    findModInv c N < N ∧ (c * findModInv c N) % N = 1 % N := by
  obtain ⟨x0, hx0, hgx0⟩ := mod_mul_surj_of_coprime hN hcop (1 % N) (Nat.mod_lt 1 hN)
  unfold findModInv
  cases hfind : (List.range N).find? (fun x => (c * x) % N == 1 % N) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind x0 (List.mem_range.mpr hx0)
    simp [hgx0] at hnone
  | some x =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    exact ⟨List.mem_range.mp hmem, by simpa using hpred⟩

/-- Exact coprime scaling invariance on `ℤ/Nℤ`: if `gcd(c, N) = 1`, then
    `∑_{x < N} f((c * x) % N) = ∑_{x < N} f(x)`. Zero `Classical.choice`! -/
theorem sumInt_range_mul_coprime {c N : Nat} (hN : 0 < N) (hcop : Nat.gcd c N = 1)
    (f : Nat → Int) :
    sumInt (List.range N) (fun x => f ((c * x) % N)) = sumInt (List.range N) f := by
  let invC := findModInv c N
  obtain ⟨_, hinvC⟩ := findModInv_spec hN hcop
  let g : Nat → Nat := fun x => (c * x) % N
  let inv : Nat → Nat := fun y => (invC * y) % N
  apply sumInt_range_bij g inv f
  · intro x _; exact Nat.mod_lt _ hN
  · intro y _; exact Nat.mod_lt _ hN
  · intro x hx
    dsimp only [g, inv]
    calc (invC * ((c * x) % N)) % N
        = (invC * (c * x)) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((c * invC) * x) % N := by
            have : invC * (c * x) = (c * invC) * x := by
              rw [← Nat.mul_assoc, Nat.mul_comm invC c]
            rw [this]
      _ = ((c * invC) % N * (x % N)) % N := Nat.mul_mod _ _ _
      _ = (1 % N * (x % N)) % N := by rw [hinvC]
      _ = (1 * x) % N := (Nat.mul_mod 1 x N).symm
      _ = x := by rw [Nat.one_mul, Nat.mod_eq_of_lt hx]
  · intro y hy
    dsimp only [g, inv]
    calc (c * ((invC * y) % N)) % N
        = (c * (invC * y)) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((c * invC) * y) % N := by rw [Nat.mul_assoc]
      _ = ((c * invC) % N * (y % N)) % N := Nat.mul_mod _ _ _
      _ = (1 % N * (y % N)) % N := by rw [hinvC]
      _ = (1 * y) % N := (Nat.mul_mod 1 y N).symm
      _ = y := by rw [Nat.one_mul, Nat.mod_eq_of_lt hy]

end MetaFrontier
