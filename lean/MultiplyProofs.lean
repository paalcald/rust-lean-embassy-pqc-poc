import NttProofs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
open Aeneas Aeneas.Std Result

/-!
# Multiplying through the NTT multiplies polynomials

The main theorem is `multiply_through_ntt`, at the end.
-/

namespace mlkem_field

/-! ## The Rust loop -/

@[step]
theorem gamma_spec (i : Std.Usize) (hi : i.val < 128) :
    ntt.gamma i ⦃ r => Canonical r ∧ toF r = (17 : F) ^ (2 * bitRev7 i.val + 1) ⦄ := by
  unfold ntt.gamma
  rw [← root_leaf i.val hi]
  have hr : root (128 + i.val) =
      if i.val % 2 = 1 then -tbl (64 + i.val / 2) else tbl (64 + i.val / 2) := by
    unfold root
    rw [ite_eq_right (by omega), show (128 + i.val) / 2 = 64 + i.val / 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left h]
  rw [hr]
  step as ⟨ i1, hi1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ zeta, hzc, hz ⟩
  step as ⟨ i3, hi3 ⟩
  have e : i2.val = 64 + i.val / 2 := by omega
  rw [e] at hz
  split
  · rename_i h
    have h : i.val % 2 = 1 := by scalar_tac
    have h0 : Canonical (0#u16 : FieldElement) := by simp [Canonical]
    step as ⟨ r, hrc, hr ⟩
    refine ⟨hrc, ?_⟩
    rw [hr, hz, ite_eq_left h]
    simp [toF]
  · rename_i h
    have h : ¬ i.val % 2 = 1 := by scalar_tac
    rw [ite_eq_right h]
    have done : Canonical zeta ∧ toF zeta = tbl (64 + i.val / 2) := ⟨hzc, hz⟩
    simpa using done

/-- FIPS 203, Algorithms 11 and 12, for pair `i`. -/
def PairProduct (a b c : Coeffs) (i : Nat) : Prop :=
  co c (2 * i) = co a (2 * i) * co b (2 * i) +
    co a (2 * i + 1) * co b (2 * i + 1) * (17 : F) ^ (2 * bitRev7 i + 1) ∧
  co c (2 * i + 1) = co a (2 * i) * co b (2 * i + 1) + co a (2 * i + 1) * co b (2 * i)

/-- `multiply` never panics and computes `MultiplyNTTs`. -/
@[step]
theorem multiply_spec (a b : ntt.NttPolynomial) (ha : Canon a) (hb : Canon b) :
    ntt.NttPolynomial.multiply a b ⦃ c => Canon c ∧ ∀ i < 128, PairProduct a b c i ⦄ := by
  unfold ntt.NttPolynomial.multiply ntt.NttPolynomial.multiply_loop
  have hN : ntt.N.val = 256 := by simp [ntt.N]
  have key : loop (fun (self1, rhs1, product1, i1) =>
      ntt.NttPolynomial.multiply_loop.body self1 rhs1 product1 i1)
      (a, b, Array.repeat 256#usize 0#u16, 0#usize)
      ⦃ c => Canon c ∧ ∀ i < 128, PairProduct a b c i ⦄ := by
    apply loop.spec_decr_nat (measure := fun (_, _, _, i) => 128 - i.val)
      (inv := fun (a', b', c, i) => a' = a ∧ b' = b ∧ i.val ≤ 128 ∧ Canon c ∧
        ∀ j < i.val, PairProduct a b c j)
    · rintro ⟨a', b', c, i⟩ ⟨rfl, rfl, hi, hc, hp⟩
      simp only [ntt.NttPolynomial.multiply_loop.body]
      step as ⟨ half, hhalf ⟩
      split
      · rename_i hlt
        have hlt : i.val < 128 := by scalar_tac
        step as ⟨ i2, hi2 ⟩
        step as ⟨ a0, ca0, ea0 ⟩
        step as ⟨ i3, hi3 ⟩
        step as ⟨ a1, ca1, ea1 ⟩
        step as ⟨ b0, cb0, eb0 ⟩
        step as ⟨ i4, hi4 ⟩
        step as ⟨ b1, cb1, eb1 ⟩
        step as ⟨ t0, ct0, et0 ⟩
        step as ⟨ t1, ct1, et1 ⟩
        step as ⟨ gam, cgam, egam ⟩
        step as ⟨ t2, ct2, et2 ⟩
        step as ⟨ x, cx, ex ⟩
        step as ⟨ c1, hc1 ⟩
        step as ⟨ t3, ct3, et3 ⟩
        step as ⟨ t4, ct4, et4 ⟩
        step as ⟨ y, cy, ey ⟩
        step as ⟨ i5, hi5 ⟩
        step as ⟨ c2, hc2 ⟩
        step as ⟨ i6, hi6 ⟩
        subst hc1 hc2
        refine ⟨by omega, (hc.set i2 (by omega) cx).set i5 (by omega) cy, ?_, by omega⟩
        intro j hj
        unfold PairProduct
        simp only [co_set _ i5 _ (by omega), co_set _ i2 _ (by omega)]
        by_cases hji : j = i.val
        · subst j
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
          rw [ex, ey, et0, et2, et1, et3, et4, ea0, ea1, eb0, eb1, egam, hi3, hi4, hi2]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          exact hp j (by omega)
      · rename_i hge
        have : i.val = 128 := by scalar_tac
        have done : Canon c ∧ ∀ i < 128, PairProduct a' b' c i :=
          ⟨hc, fun j hj => hp j (by omega)⟩
        simpa using done
    · refine ⟨rfl, rfl, by simp, ?_, by simp⟩
      intro k hk
      have e : (Array.repeat 256#usize (0#u16 : FieldElement)).val[k]! = 0#u16 := by
        rw [Aeneas.Std.Array.repeat_val, List.getElem!_eq_getElem?_getD,
          List.getElem?_replicate, ite_eq_left (by simpa using hk)]
        rfl
      rw [e]
      simp [Canonical]
  step with key as ⟨ c, hc, hp ⟩
  exact ⟨hc, hp⟩

/-! ## Polynomial multiplication modulo `X^256 + 1` -/

/-- Coefficient `k` of `f * g` modulo `X^256 + 1`: multiply out, then replace `X^256` by `-1`. -/
def negacyclic (f g : Nat → F) (k : Nat) : F :=
  ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256,
    if i + j = k then f i * g j else if i + j = k + 256 then -(f i * g j) else 0

/-- Evaluating at any `x` with `x^256 = -1` turns `negacyclic` into a product. -/
theorem eval_negacyclic {R : Type*} [CommRing R] [Algebra F R] (x : R) (hx : x ^ 256 = -1)
    (f g : Nat → F) :
    ∑ k ∈ Finset.range 256, algebraMap F R (negacyclic f g k) * x ^ k =
      (∑ i ∈ Finset.range 256, algebraMap F R (f i) * x ^ i) *
        ∑ j ∈ Finset.range 256, algebraMap F R (g j) * x ^ j := by
  rw [Finset.sum_mul_sum]
  simp only [negacyclic, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  by_cases h : i + j < 256
  · rw [Finset.sum_eq_single (i + j)]
    · rw [ite_eq_left rfl, map_mul, pow_add]; ring
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, zero_mul]
    · intro hn
      exact absurd (Finset.mem_range.mpr h) hn
  · rw [Finset.sum_eq_single (i + j - 256)]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), map_neg, map_mul]
      have e : x ^ i * x ^ j = x ^ (i + j - 256) * x ^ 256 := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hx] at e
      linear_combination (-(algebraMap F R (f i) * algebraMap F R (g j))) * e
    · intro k hk hne
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, zero_mul]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn

/-! ## The NTT turns that product into pairwise products -/

/-- The even (`p = 0`) or odd (`p = 1`) half of `f`, evaluated at `z`. -/
def half (f : Nat → F) (z : F) (p : Nat) : F := ∑ m ∈ Finset.range 128, f (2 * m + p) * z ^ m

theorem sum_even_odd' {M : Type*} [AddCommMonoid M] (h : Nat → M) (n : Nat) :
    ∑ m ∈ Finset.range (2 * n), h m = ∑ m ∈ Finset.range n, (h (2 * m) + h (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

/-- `F[X] / (X^2 - z)`. -/
abbrev Quad (z : F) := QuadraticAlgebra F z 0

theorem quad_X_sq (z : F) : (⟨0, 1⟩ : Quad z) ^ 2 = algebraMap F (Quad z) z := by
  rw [sq]
  ext <;> simp

theorem eval_quad (f : Nat → F) (z : F) :
    ∑ k ∈ Finset.range 256, algebraMap F (Quad z) (f k) * (⟨0, 1⟩ : Quad z) ^ k =
      ⟨half f z 0, half f z 1⟩ := by
  rw [show 256 = 2 * 128 from rfl, sum_even_odd']
  have h (m : Nat) : algebraMap F (Quad z) (f (2 * m)) * (⟨0, 1⟩ : Quad z) ^ (2 * m) +
      algebraMap F (Quad z) (f (2 * m + 1)) * (⟨0, 1⟩ : Quad z) ^ (2 * m + 1) =
      algebraMap F (Quad z) (f (2 * m + 0) * z ^ m) +
        algebraMap F (Quad z) (f (2 * m + 1) * z ^ m) * ⟨0, 1⟩ := by
    rw [pow_succ, pow_mul, quad_X_sq, ← map_pow, map_mul, map_mul, Nat.add_zero]; ring_nf
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum]
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, half]
    ring
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, half]
    ring

theorem half_negacyclic (f g : Nat → F) (z : F) (hz : z ^ 128 = -1) :
    half (negacyclic f g) z 0 = half f z 0 * half g z 0 + half f z 1 * half g z 1 * z ∧
    half (negacyclic f g) z 1 = half f z 0 * half g z 1 + half f z 1 * half g z 0 := by
  have hx : (⟨0, 1⟩ : Quad z) ^ 256 = -1 := by
    rw [show 256 = 2 * 128 from rfl, pow_mul, quad_X_sq, ← map_pow, hz, map_neg, map_one]
  have h := eval_negacyclic (⟨0, 1⟩ : Quad z) hx f g
  rw [eval_quad, eval_quad, eval_quad] at h
  constructor
  · have := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_mul] at this
    rw [this]; ring
  · have := congrArg QuadraticAlgebra.im h
    simp only [QuadraticAlgebra.im_mul] at this
    rw [this]; ring

theorem leaf_pow_128 (e : Nat) : ((17 : F) ^ (2 * e + 1)) ^ 128 = -1 := by
  have h : (17 : F) ^ 128 = -1 := by decide +kernel
  rw [← pow_mul, mul_comm, pow_mul, h]
  exact Odd.neg_one_pow ⟨e, rfl⟩

/-! ## Uniqueness: the NTT determines the polynomial -/

/-- The array of canonical field elements with the given coefficients. -/
def ofFun (v : Nat → F) : Coeffs :=
  Aeneas.Std.Array.from
    (List.ofFn fun i : Fin 256 => (U16.ofNatCore (v i).val (by
      have := ZMod.val_lt (v i); simp; omega) : FieldElement))
    (by rw [List.length_ofFn]; rfl)

theorem ofFun_val (v : Nat → F) (k : Nat) (hk : k < 256) :
    ((ofFun v).val[k]!).val = (v k).val := by
  unfold ofFun
  rw [Aeneas.Std.Array.from_val, getElem!_pos _ k (by rwa [List.length_ofFn]),
    List.getElem_ofFn, U16.ofNatCore_val_eq]

theorem ofFun_canon (v : Nat → F) : Canon (ofFun v) := by
  intro k hk
  unfold Canonical
  rw [ofFun_val v k hk]
  exact ZMod.val_lt (v k)

theorem co_ofFun (v : Nat → F) (k : Nat) (hk : k < 256) : co (ofFun v) k = v k := by
  unfold co toF
  rw [ofFun_val v k hk, ZMod.natCast_zmod_val]

theorem ok_of_spec {α : Type*} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

/-- If `p` is the NTT of `h`, then `inverse_ntt p` returns `h`. -/
theorem inverse_ntt_of_isNtt {h p : Coeffs} (hh : Canon h) (hp : Canon p) (hn : IsNtt h p) :
    ntt.NttPolynomial.inverse_ntt p ⦃ r => r = h ⦄ := by
  obtain ⟨p', e, hp', hn'⟩ := ok_of_spec (ntt_spec h hh)
  have : p' = p := by
    apply ext_co hp' hp
    intro k hk
    have e1 := hn' (k / 2) (by omega) (k % 2) (by omega)
    have e2 := hn (k / 2) (by omega) (k % 2) (by omega)
    rw [Nat.div_add_mod] at e1 e2
    rw [e1, e2]
  have hi := inverse_ntt_ntt h hh
  rw [e, this] at hi
  simpa using hi

/-! ## Main theorem -/

theorem IsNtt.half {f fHat : Coeffs} (h : IsNtt f fHat) {i p : Nat} (hi : i < 128) (hp : p < 2) :
    co fHat (2 * i + p) = half (co f) ((17 : F) ^ (2 * bitRev7 i + 1)) p := by
  rw [h i hi p hp]
  exact Finset.sum_congr rfl fun m _ => by rw [pow_mul]

/-- `ntt`, `multiply` and `inverse_ntt` together never panic and multiply two
polynomials modulo `X^256 + 1`, coefficient by coefficient. -/
theorem multiply_through_ntt (f g : ntt.Polynomial) (hf : Canon f) (hg : Canon g) :
    (do
      let fHat ← ntt.Polynomial.ntt f
      let gHat ← ntt.Polynomial.ntt g
      let product ← ntt.NttPolynomial.multiply fHat gHat
      ntt.NttPolynomial.inverse_ntt product)
    ⦃ h => Canon h ∧ ∀ k < 256, co h k = negacyclic (co f) (co g) k ⦄ := by
  step with ntt_spec as ⟨ fHat, cf, nf ⟩
  step with ntt_spec as ⟨ gHat, cg, ng ⟩
  step as ⟨ c, cc, hc ⟩
  have hn : IsNtt (ofFun (negacyclic (co f) (co g))) c := by
    intro i hi p hp
    have hz := leaf_pow_128 (bitRev7 i)
    obtain ⟨h0, h1⟩ := half_negacyclic (co f) (co g) _ hz
    obtain ⟨c0, c1⟩ := hc i hi
    have f0 := nf.half hi (p := 0) (by omega)
    have f1 := nf.half hi (p := 1) (by omega)
    have g0 := ng.half hi (p := 0) (by omega)
    have g1 := ng.half hi (p := 1) (by omega)
    rw [Nat.add_zero] at f0 g0
    have goal : co c (2 * i + p) =
        half (negacyclic (co f) (co g)) ((17 : F) ^ (2 * bitRev7 i + 1)) p := by
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · rw [Nat.add_zero, c0, h0, f0, f1, g0, g1]
      · rw [c1, h1, f0, f1, g0, g1]
    rw [goal]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [co_ofFun _ _ (by omega), pow_mul]
  step with inverse_ntt_of_isNtt (ofFun_canon _) cc hn as ⟨ r, hr ⟩
  subst hr
  exact ⟨ofFun_canon _, fun k hk => co_ofFun _ k hk⟩

/-! ## The same statement about mathlib polynomials -/

open Polynomial in
/-- The polynomial that a coefficient array stands for. -/
noncomputable def toPoly (f : Coeffs) : F[X] := ∑ k ∈ Finset.range 256, C (co f k) * X ^ k

open Polynomial in
/-- In `F[X] / (X^256 + 1)`, the ring ML-KEM is defined over, the result is `f * g`. -/
theorem toPoly_mul {f g h : Coeffs} (hh : ∀ k < 256, co h k = negacyclic (co f) (co g) k) :
    AdjoinRoot.mk (X ^ 256 + 1 : F[X]) (toPoly h) =
      AdjoinRoot.mk (X ^ 256 + 1) (toPoly f * toPoly g) := by
  have hx : (AdjoinRoot.root (X ^ 256 + 1 : F[X])) ^ 256 = -1 := by
    have := AdjoinRoot.eval₂_root (X ^ 256 + 1 : F[X])
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at this
    exact eq_neg_of_add_eq_zero_left this
  have key := eval_negacyclic _ hx (co f) (co g)
  have e (v : Coeffs) : AdjoinRoot.mk (X ^ 256 + 1 : F[X]) (toPoly v) =
      ∑ k ∈ Finset.range 256, algebraMap F (AdjoinRoot (X ^ 256 + 1 : F[X])) (co v k) *
        AdjoinRoot.root (X ^ 256 + 1 : F[X]) ^ k := by
    simp [toPoly, map_sum, AdjoinRoot.algebraMap_eq]
  rw [map_mul, e f, e g, ← key, e h]
  exact Finset.sum_congr rfl fun k hk => by rw [hh k (Finset.mem_range.mp hk)]

end mlkem_field

#print axioms mlkem_field.multiply_spec
#print axioms mlkem_field.multiply_through_ntt
#print axioms mlkem_field.toPoly_mul
