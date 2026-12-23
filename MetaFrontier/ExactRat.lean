/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
-/

namespace MetaFrontier

/-- Exact unreduced rational number `num / den` with `den > 0`. Zero floats, zero Mathlib. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, by omega⟩
def mkPos (num : Int) (den : Nat) (h : 0 < den) : QRat := ⟨num, den, h⟩

def zero : QRat := ofInt 0
def one : QRat := ofInt 1

/-- Cross-multiplied exact rational equivalence. -/
def eqv (a b : QRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

infix:50 " ≈q " => eqv

/-- Cross-multiplied exact order `a ≤ b`. -/
def le (a b : QRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Cross-multiplied exact strict order `a < b`. -/
def lt (a b : QRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

instance (a b : QRat) : Decidable (a ≈q b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))
instance (a b : QRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def pow (a : QRat) : Nat → QRat
  | 0 => one
  | k + 1 => mul (pow a k) a

instance : Zero QRat := ⟨zero⟩
instance : One QRat := ⟨one⟩
instance : Neg QRat := ⟨neg⟩
instance : Add QRat := ⟨add⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : HPow QRat Nat QRat := ⟨pow⟩

theorem den_int_pos (a : QRat) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem eqv_refl (a : QRat) : a ≈q a := rfl

theorem eqv_symm {a b : QRat} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : QRat} (h1 : a ≈q b) (h2 : b ≈q c) : a ≈q c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) =
      (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := Int.mul_right_comm _ _ _
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem le_refl (a : QRat) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : QRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have m1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have eq1 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have m3 : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := m1
      _ = (b.num * (c.den : Int)) * (a.den : Int) := eq1
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) := m2
      _ = (c.num * (a.den : Int)) * (b.den : Int) := Int.mul_right_comm _ _ _
  exact Int.le_of_mul_le_mul_right m3 hb

theorem le_of_lt {a b : QRat} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem lt_of_le_of_lt {a b c : QRat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change b.num * (c.den : Int) < c.num * (b.den : Int) at h2
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have m1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have eq1 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have m3 : (a.num * (c.den : Int)) * (b.den : Int) < (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) := m1
      _ = (b.num * (c.den : Int)) * (a.den : Int) := eq1
      _ < (c.num * (b.den : Int)) * (a.den : Int) := m2
      _ = (c.num * (a.den : Int)) * (b.den : Int) := Int.mul_right_comm _ _ _
  exact Int.lt_of_mul_lt_mul_right m3 (by omega)

theorem nonneg_iff (a : QRat) : (0 : QRat) ≤ a ↔ 0 ≤ a.num := by
  change (0 : Int) * (a.den : Int) ≤ a.num * 1 ↔ 0 ≤ a.num
  simp

theorem pos_iff (a : QRat) : (0 : QRat) < a ↔ 0 < a.num := by
  change (0 : Int) * (a.den : Int) < a.num * 1 ↔ 0 < a.num
  simp

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  have hc := den_int_pos c
  have hd := den_int_pos d
  have h1' : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
             b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
              b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (by omega) (by omega))
    have eL : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
              a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp [Int.mul_assoc, Int.mul_left_comm]
    have eR : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
              b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [eL, eR]; exact p1
  have h2' : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
             d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have p2 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
              d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (by omega) (by omega))
    have eL : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
              c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have eR : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
              d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [eL, eR]; exact p2
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  exact Int.add_le_add h1' h2'

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (hc : (0 : QRat) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have hc0 : 0 ≤ c.num := (nonneg_iff c).mp hc
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcd : 0 ≤ c.num * (c.den : Int) := Int.mul_nonneg hc0 (by have := den_int_pos c; omega)
  have h := Int.mul_le_mul_of_nonneg_left hab hcd
  have eL : c.num * (c.den : Int) * (a.num * (b.den : Int)) =
            c.num * a.num * ((c.den : Int) * (b.den : Int)) := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have eR : c.num * (c.den : Int) * (b.num * (a.den : Int)) =
            c.num * b.num * ((c.den : Int) * (a.den : Int)) := by
    simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [← eL, ← eR]; exact h

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (hc : (0 : QRat) ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have hc0 : 0 ≤ c.num := (nonneg_iff c).mp hc
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤
         (b.num * c.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  have hcd : 0 ≤ c.num * (c.den : Int) := Int.mul_nonneg hc0 (by have := den_int_pos c; omega)
  have h := Int.mul_le_mul_of_nonneg_right hab hcd
  have eL : a.num * (b.den : Int) * (c.num * (c.den : Int)) =
            a.num * c.num * ((b.den : Int) * (c.den : Int)) := by
    simp [Int.mul_assoc, Int.mul_left_comm]
  have eR : b.num * (a.den : Int) * (c.num * (c.den : Int)) =
            b.num * c.num * ((a.den : Int) * (c.den : Int)) := by
    simp [Int.mul_assoc, Int.mul_left_comm]
  rw [← eL, ← eR]; exact h

theorem pow_num (a : QRat) (k : Nat) : (a ^ k).num = a.num ^ k := by
  induction k with
  | zero =>
    change (1 : Int) = a.num ^ 0
    simp
  | succ k ih =>
    change (a ^ k).num * a.num = a.num ^ (k + 1)
    rw [ih, Int.pow_succ]

theorem pow_den (a : QRat) (k : Nat) : (a ^ k).den = a.den ^ k := by
  induction k with
  | zero =>
    change (1 : Nat) = a.den ^ 0
    simp
  | succ k ih =>
    change (a ^ k).den * a.den = a.den ^ (k + 1)
    rw [ih, Nat.pow_succ]

theorem sq_nonneg (a : QRat) : (0 : QRat) ≤ a * a := by
  rw [nonneg_iff]
  change 0 ≤ a.num * a.num
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a.num := by omega
    have hm : 0 ≤ (-a.num) * (-a.num) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hm
    exact hm

theorem sumQRat_nonneg_of_all {α : Type} (l : List α) (f : α → QRat)
    (h : ∀ x ∈ l, (0 : QRat) ≤ f x) :
    (0 : QRat) ≤ l.foldr (fun x acc => f x + acc) 0 := by
  induction l with
  | nil => exact le_refl 0
  | cons a t ih =>
    simp only [List.foldr_cons]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hsum := add_le_add ha ht
    have h0 : (0 : QRat) ≤ (0 : QRat) + (0 : QRat) := by decide
    exact le_trans h0 hsum

end QRat

end MetaFrontier
