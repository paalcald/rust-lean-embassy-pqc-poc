import MlkemField
open Aeneas Aeneas.Std Result

/-!
# Correctness of the ML-KEM field arithmetic

`f x ⦃ r => P r ⦄` says that `f x` returns normally (no panic, no overflow) and
that its result `r` satisfies `P r`.
-/

namespace mlkem_field

/-- The invariant behind `FieldElement`: the stored value is below `Q`. -/
def Canonical (a : FieldElement) : Prop := a.val < 3329

@[step]
theorem reduce_once_spec (x : Std.U16) (hx : x.val < 2 * 3329) :
    reduce_once x ⦃ r => r.val = x.val % 3329 ⦄ := by
  unfold reduce_once
  step*
  have hQ : Q.val = 3329 := by simp [Q]
  have hs : UScalar.size .U16 = 65536 := by simp [U16.size_eq]
  have hd : difference.val = (x.val + (65536 - 3329)) % 65536 := by
    rw [difference_post, core.num.U16.wrapping_sub_val_eq, hQ, hs]
  have hi : i.val = difference.val / 32768 := by
    rw [i_post, Nat.shiftRight_eq_div_pow]
  have hm : mask.val = (65536 - i.val) % 65536 := by
    rw [mask_post, core.num.U16.wrapping_sub_val_eq, hs]; simp
  have hr : i1.val = Q.val &&& mask.val := by simp [i1_post]
  rw [core.num.U16.wrapping_add_val_eq, hr, hQ, hs]
  by_cases h : x.val < 3329
  · have h1 : mask.val = 65535 := by omega
    rw [h1, show 3329 &&& 65535 = 3329 from rfl]
    omega
  · have h1 : mask.val = 0 := by omega
    rw [h1, Nat.and_zero]
    omega

@[step]
theorem barrett_reduce_spec (x : Std.U32) (hx : x.val < 2 ^ 24) :
    barrett_reduce x ⦃ r => r.val = x.val % 3329 ⦄ := by
  unfold barrett_reduce
  have hM : BARRETT_MULTIPLIER.val = 5039 := by simp [BARRETT_MULTIPLIER]
  have hS : BARRETT_SHIFT.val = 24 := by simp [BARRETT_SHIFT]
  have hQ : Q.val = 3329 := by simp [Q]
  step as ⟨ i, hi ⟩
  have hi : i.val = x.val := by rw [hi]; simp
  step as ⟨ i1, hi1 ⟩
  rw [hi, hM] at hi1
  step as ⟨ i2, hi2 ⟩
  rw [hi1, hS, Nat.shiftRight_eq_div_pow] at hi2
  step as ⟨ quotient, hq ⟩
  have hq : quotient.val = x.val * 5039 / 2 ^ 24 := by
    rw [hq, UScalar.cast_val_eq, hi2]
    exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨ i3, hi3 ⟩
  have hi3 : i3.val = 3329 := by rw [hi3, UScalar.cast_val_eq, hQ]; rfl
  step as ⟨ i4, hi4 ⟩
  rw [hi3, hq] at hi4
  step as ⟨ remainder, hr ⟩
  step as ⟨ i5, hi5 ⟩
  have hi5 : i5.val = remainder.val := by
    rw [hi5, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨ r, h ⟩
  omega

theorem FieldElement.new_spec (value : Std.U16) :
    FieldElement.new value ⦃ r =>
      r = if value.val < 3329 then some value else none ⦄ := by
  unfold FieldElement.new
  have hQ : Q.val = 3329 := by simp [Q]
  split <;> simp_all [UScalar.lt_equiv]

theorem FieldElement.add_spec (a b : FieldElement) (ha : Canonical a) (hb : Canonical b) :
    FieldElement.add a b ⦃ r => Canonical r ∧ r.val = (a.val + b.val) % 3329 ⦄ := by
  unfold FieldElement.add Canonical at *
  step as ⟨ i, hi ⟩
  step as ⟨ r, hr ⟩
  omega

theorem FieldElement.sub_spec (a b : FieldElement) (ha : Canonical a) (hb : Canonical b) :
    FieldElement.sub a b ⦃ r =>
      Canonical r ∧ (r.val : Int) = ((a.val : Int) - b.val) % 3329 ⦄ := by
  unfold FieldElement.sub Canonical at *
  have hQ : Q.val = 3329 := by simp [Q]
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ r, hr ⟩
  omega

theorem FieldElement.mul_spec (a b : FieldElement) (ha : Canonical a) (hb : Canonical b) :
    FieldElement.mul a b ⦃ r => Canonical r ∧ r.val = (a.val * b.val) % 3329 ⦄ := by
  unfold FieldElement.mul Canonical at *
  have hab : a.val * b.val ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  have hi : i.val = a.val := by rw [hi]; simp
  have hi1 : i1.val = b.val := by rw [hi1]; simp
  step as ⟨ i2, hi2 ⟩
  rw [hi, hi1] at hi2
  step as ⟨ r, hr ⟩
  rw [hr, hi2]
  omega

end mlkem_field

#print axioms mlkem_field.FieldElement.new_spec
#print axioms mlkem_field.FieldElement.add_spec
#print axioms mlkem_field.FieldElement.sub_spec
#print axioms mlkem_field.FieldElement.mul_spec
