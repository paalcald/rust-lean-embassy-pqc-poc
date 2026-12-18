import MlkemFieldProofs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals
open Aeneas Aeneas.Std Result

namespace mlkem_field

/-- The mathematical field ML-KEM works in. -/
abbrev F := ZMod 3329

/-- The field element that a Rust `FieldElement` stands for. -/
def toF (a : FieldElement) : F := (a.val : F)

@[step]
theorem add_toF (a b : FieldElement) (ha : Canonical a) (hb : Canonical b) :
    FieldElement.add a b ⦃ r => Canonical r ∧ toF r = toF a + toF b ⦄ := by
  step with FieldElement.add_spec as ⟨ r, hc, hr ⟩
  refine ⟨hc, ?_⟩
  simp only [toF, hr, ZMod.natCast_mod, Nat.cast_add]

@[step]
theorem mul_toF (a b : FieldElement) (ha : Canonical a) (hb : Canonical b) :
    FieldElement.mul a b ⦃ r => Canonical r ∧ toF r = toF a * toF b ⦄ := by
  step with FieldElement.mul_spec as ⟨ r, hc, hr ⟩
  refine ⟨hc, ?_⟩
  simp only [toF, hr, ZMod.natCast_mod, Nat.cast_mul]

@[step]
theorem sub_toF (a b : FieldElement) (ha : Canonical a) (hb : Canonical b) :
    FieldElement.sub a b ⦃ r => Canonical r ∧ toF r = toF a - toF b ⦄ := by
  step with FieldElement.sub_spec as ⟨ r, hc, hr ⟩
  refine ⟨hc, ?_⟩
  have h : ((r.val : Int) : F) = (((a.val : Int) - b.val : Int) : F) := by
    rw [hr]; exact ZMod.intCast_mod _ 3329
  simpa [toF] using h

abbrev Coeffs := Array FieldElement 256#usize

/-- Every stored coefficient is below `Q`. -/
def Canon (f : Coeffs) : Prop := ∀ k < 256, Canonical f.val[k]!

/-- Coefficient `k`, as a field element. -/
def co (f : Coeffs) (k : Nat) : F := toF f.val[k]!

theorem len256 (f : Coeffs) : f.val.length = 256 := by simp

theorem co_set (f : Coeffs) (i : Std.Usize) (x : FieldElement) (hi : i.val < 256) (k : Nat) :
    co (f.set i x) k = if k = i.val then toF x else co f k := by
  have := len256 f
  unfold co
  rw [Array.set_val_eq]
  split
  · subst k; simp [this, hi]
  · rename_i h
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem Canon.set {f : Coeffs} (hf : Canon f) (i : Std.Usize) {x : FieldElement}
    (hi : i.val < 256) (hx : Canonical x) : Canon (f.set i x) := by
  have := len256 f
  intro k hk
  rw [Array.set_val_eq]
  by_cases h : k = i.val
  · subst k; simpa [List.getElem!_eq_getElem?_getD, this, hi] using hx
  · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)] using hf k hk

@[step]
theorem index_co (f : Coeffs) (i : Std.Usize) (hf : Canon f) (hi : i.val < 256) :
    Array.index_usize f i ⦃ x => Canonical x ∧ toF x = co f i.val ⦄ := by
  have := len256 f
  step as ⟨ x, hx ⟩
  have h : f.val[i.val]! = x := by rw [hx]; simp [this, hi]
  exact ⟨h ▸ hf i.val hi, by rw [co, h]⟩

/-- `g` is `f` with the first `n` butterflies of one block applied. -/
def BlockStep (lo hi : F → F → F) (f g : Coeffs) (start len n : Nat) : Prop :=
  (∀ r < n, co g (start + r) = lo (co f (start + r)) (co f (start + len + r)) ∧
    co g (start + len + r) = hi (co f (start + r)) (co f (start + len + r))) ∧
  (∀ k, k < start ∨ (start + n ≤ k ∧ k < start + len) ∨ start + len + n ≤ k →
    co g k = co f k)

theorem BlockStep.next {lo hi : F → F → F} {f g : Coeffs} {start len n : Nat}
    (h : BlockStep lo hi f g start len n) (hn : n < len) {i i' : Std.Usize}
    (hi1 : i.val = start + n) (hi2 : i'.val = start + len + n) (hb : start + 2 * len ≤ 256)
    {x y : FieldElement}
    (hx : toF x = lo (co g (start + n)) (co g (start + len + n)))
    (hy : toF y = hi (co g (start + n)) (co g (start + len + n))) :
    BlockStep lo hi f ((g.set i x).set i' y) start len (n + 1) := by
  obtain ⟨h1, h2⟩ := h
  have e1 := h2 (start + n) (by omega)
  have e2 := h2 (start + len + n) (by omega)
  rw [e1, e2] at hx hy
  constructor
  · intro r hr
    simp only [co_set _ i' _ (by omega), co_set _ i _ (by omega), hi1, hi2]
    by_cases hrn : r = n
    · subst r
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨hx, hy⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact h1 r (by omega)
  · intro k hk
    rw [co_set _ i' _ (by omega), co_set _ i _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact h2 k (by omega)

@[step]
theorem ntt_block_spec (f : Coeffs) (start len : Std.Usize) (zeta : FieldElement)
    (hf : Canon f) (hz : Canonical zeta) (hb : start.val + 2 * len.val ≤ 256) :
    ntt.ntt_block f start len zeta ⦃ g => Canon g ∧
      BlockStep (fun a b => a + toF zeta * b) (fun a b => a - toF zeta * b)
        f g start.val len.val len.val ⦄ := by
  unfold ntt.ntt_block ntt.ntt_block_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => len.val - j.val)
    (inv := fun (g, j) => j.val ≤ len.val ∧ Canon g ∧
      BlockStep (fun a b => a + toF zeta * b) (fun a b => a - toF zeta * b)
        f g start.val len.val j.val)
  · rintro ⟨g, j⟩ ⟨hj, hg, hs⟩
    simp only [ntt.ntt_block_loop.body]
    split
    · rename_i hlt
      have hlt : j.val < len.val := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ low, hlc, hlow ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ fe, hfc, hfe ⟩
      step as ⟨ t, htc, ht ⟩
      step as ⟨ x, hxc, hx ⟩
      step as ⟨ f1, hf1 ⟩
      step as ⟨ y, hyc, hy ⟩
      step as ⟨ i3, hi3 ⟩
      step as ⟨ f2, hf2 ⟩
      step as ⟨ j1, hj1 ⟩
      subst hf1 hf2
      refine ⟨by omega, (hg.set i (by omega) hxc).set i3 (by omega) hyc, ?_, by omega⟩
      rw [hj1]
      have e2 : i2.val = start.val + len.val + j.val := by omega
      refine hs.next hlt hi (by omega) hb ?_ ?_
      · rw [hx, ht, hlow, hfe, hi, e2]
      · rw [hy, ht, hlow, hfe, hi, e2]
    · rename_i hge
      have : j.val = len.val := by scalar_tac
      simpa [this] using ⟨hg, this ▸ hs⟩
  · exact ⟨by simp, hf, by simp [BlockStep]⟩

@[step]
theorem inverse_ntt_block_spec (f : Coeffs) (start len : Std.Usize) (zeta : FieldElement)
    (hf : Canon f) (hz : Canonical zeta) (hb : start.val + 2 * len.val ≤ 256) :
    ntt.inverse_ntt_block f start len zeta ⦃ g => Canon g ∧
      BlockStep (fun a b => a + b) (fun a b => toF zeta * (b - a))
        f g start.val len.val len.val ⦄ := by
  unfold ntt.inverse_ntt_block ntt.inverse_ntt_block_loop
  apply loop.spec_decr_nat (measure := fun (_, j) => len.val - j.val)
    (inv := fun (g, j) => j.val ≤ len.val ∧ Canon g ∧
      BlockStep (fun a b => a + b) (fun a b => toF zeta * (b - a))
        f g start.val len.val j.val)
  · rintro ⟨g, j⟩ ⟨hj, hg, hs⟩
    simp only [ntt.inverse_ntt_block_loop.body]
    split
    · rename_i hlt
      have hlt : j.val < len.val := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ low, hlc, hlow ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ high, hhc, hhigh ⟩
      step as ⟨ x, hxc, hx ⟩
      step as ⟨ f1, hf1 ⟩
      step as ⟨ d, hdc, hd ⟩
      step as ⟨ y, hyc, hy ⟩
      step as ⟨ i3, hi3 ⟩
      step as ⟨ f2, hf2 ⟩
      step as ⟨ j1, hj1 ⟩
      subst hf1 hf2
      refine ⟨by omega, (hg.set i (by omega) hxc).set i3 (by omega) hyc, ?_, by omega⟩
      rw [hj1]
      have e2 : i2.val = start.val + len.val + j.val := by omega
      refine hs.next hlt hi (by omega) hb ?_ ?_
      · rw [hx, hlow, hhigh, hi, e2]
      · rw [hy, hd, hlow, hhigh, hi, e2]
    · rename_i hge
      have : j.val = len.val := by scalar_tac
      simpa [this] using ⟨hg, this ▸ hs⟩
  · exact ⟨by simp, hf, by simp [BlockStep]⟩

/-! ## Layers -/

/-- Entry `i` of the Rust table. -/
def tbl (i : Nat) : F := toF ntt.ZETAS.val[i]!

theorem zetas_canonical : ∀ i < 128, Canonical ntt.ZETAS.val[i]! := by
  unfold ntt.ZETAS Canonical
  decide +kernel

@[step]
theorem index_zetas (i : Std.Usize) (hi : i.val < 128) :
    Array.index_usize ntt.ZETAS i ⦃ x => Canonical x ∧ toF x = tbl i.val ⦄ := by
  have hl : ntt.ZETAS.val.length = 128 := by simp
  step as ⟨ x, hx ⟩
  have h : ntt.ZETAS.val[i.val]! = x := by rw [hx]; simp [hl, hi]
  exact ⟨h ▸ zetas_canonical i.val hi, by rw [tbl, h]⟩

/-- `g` is `f` with the butterflies of the first `n` blocks applied; block `b` uses `z b`. -/
def LayerStep (lo hi : F → F → F → F) (z : Nat → F) (f g : Coeffs) (len n : Nat) : Prop :=
  (∀ b < n, ∀ r < len,
    co g (2 * len * b + r) =
      lo (z b) (co f (2 * len * b + r)) (co f (2 * len * b + len + r)) ∧
    co g (2 * len * b + len + r) =
      hi (z b) (co f (2 * len * b + r)) (co f (2 * len * b + len + r))) ∧
  (∀ k, 2 * len * n ≤ k → co g k = co f k)

theorem LayerStep.next {lo hi : F → F → F → F} {z : Nat → F} {f g h : Coeffs} {len n : Nat}
    (hs : LayerStep lo hi z f g len n)
    (hb : BlockStep (lo (z n)) (hi (z n)) g h (2 * len * n) len len) :
    LayerStep lo hi z f h len (n + 1) := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨b1, b2⟩ := hb
  constructor
  · intro b hbn r hr
    by_cases hbe : b = n
    · subst b
      rw [← h2 (2 * len * n + r) (by omega), ← h2 (2 * len * n + len + r) (by omega)]
      exact b1 r hr
    · have hle : 2 * len * (b + 1) ≤ 2 * len * n := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hle
      rw [b2 _ (by omega), b2 _ (by omega)]
      exact h1 b (by omega) r hr
  · intro k hk
    rw [Nat.mul_add, Nat.mul_one] at hk
    rw [b2 k (by omega), h2 k (by omega)]

abbrev FwdLayer (f g : Coeffs) (blocks len : Nat) : Prop :=
  LayerStep (fun z a b => a + z * b) (fun z a b => a - z * b) (fun b => tbl (blocks + b))
    f g len blocks

abbrev InvLayer (f g : Coeffs) (blocks len : Nat) : Prop :=
  LayerStep (fun _ a b => a + b) (fun z a b => z * (b - a)) (fun b => tbl (2 * blocks - 1 - b))
    f g len blocks

@[step]
theorem ntt_layer_spec (f : Coeffs) (blocks len : Std.Usize) (hf : Canon f)
    (hbl : 2 * len.val * blocks.val = 256) (hb : blocks.val ≤ 64) :
    ntt.ntt_layer f blocks len ⦃ g => Canon g ∧ FwdLayer f g blocks.val len.val ⦄ := by
  unfold ntt.ntt_layer ntt.ntt_layer_loop
  have hlen : 2 * len.val ≤ 256 := by
    have : 0 < blocks.val := by
      rcases Nat.eq_zero_or_pos blocks.val with h | h
      · simp [h] at hbl
      · exact h
    calc 2 * len.val = 2 * len.val * 1 := by omega
      _ ≤ 2 * len.val * blocks.val := Nat.mul_le_mul_left _ this
      _ = 256 := hbl
  apply loop.spec_decr_nat (measure := fun (_, b) => blocks.val - b.val)
    (inv := fun (g, b) => b.val ≤ blocks.val ∧ Canon g ∧
      LayerStep (fun z a b => a + z * b) (fun z a b => a - z * b)
        (fun b => tbl (blocks.val + b)) f g len.val b.val)
  · rintro ⟨g, b⟩ ⟨hj, hg, hs⟩
    simp only [ntt.ntt_layer_loop.body]
    split
    · rename_i hlt
      have hlt : b.val < blocks.val := by scalar_tac
      have hle : 2 * len.val * (b.val + 1) ≤ 2 * len.val * blocks.val :=
        Nat.mul_le_mul_left _ (by omega)
      rw [hbl, Nat.mul_add, Nat.mul_one] at hle
      step as ⟨ i, hi ⟩
      have hib : i.val * b.val = 2 * len.val * b.val := by rw [hi]
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ zeta, hzc, hz ⟩
      step as ⟨ h, hhc, hh ⟩
      step as ⟨ b1, hb1 ⟩
      refine ⟨by omega, hhc, ?_, by omega⟩
      rw [hb1]
      apply hs.next
      rw [hi1, hib, hz, hi2] at hh
      exact hh
    · rename_i hge
      have : b.val = blocks.val := by scalar_tac
      simpa [this] using ⟨hg, this ▸ hs⟩
  · exact ⟨by simp, hf, by simp [LayerStep]⟩

@[step]
theorem inverse_ntt_layer_spec (f : Coeffs) (blocks len : Std.Usize) (hf : Canon f)
    (hbl : 2 * len.val * blocks.val = 256) (hb : blocks.val ≤ 64) :
    ntt.inverse_ntt_layer f blocks len ⦃ g => Canon g ∧ InvLayer f g blocks.val len.val ⦄ := by
  unfold ntt.inverse_ntt_layer ntt.inverse_ntt_layer_loop
  have hlen : 2 * len.val ≤ 256 := by
    have : 0 < blocks.val := by
      rcases Nat.eq_zero_or_pos blocks.val with h | h
      · simp [h] at hbl
      · exact h
    calc 2 * len.val = 2 * len.val * 1 := by omega
      _ ≤ 2 * len.val * blocks.val := Nat.mul_le_mul_left _ this
      _ = 256 := hbl
  apply loop.spec_decr_nat (measure := fun (_, b) => blocks.val - b.val)
    (inv := fun (g, b) => b.val ≤ blocks.val ∧ Canon g ∧
      LayerStep (fun _ a b => a + b) (fun z a b => z * (b - a))
        (fun b => tbl (2 * blocks.val - 1 - b)) f g len.val b.val)
  · rintro ⟨g, b⟩ ⟨hj, hg, hs⟩
    simp only [ntt.inverse_ntt_layer_loop.body]
    split
    · rename_i hlt
      have hlt : b.val < blocks.val := by scalar_tac
      have hle : 2 * len.val * (b.val + 1) ≤ 2 * len.val * blocks.val :=
        Nat.mul_le_mul_left _ (by omega)
      rw [hbl, Nat.mul_add, Nat.mul_one] at hle
      step as ⟨ i, hi ⟩
      step as ⟨ i1, hi1 ⟩
      step as ⟨ i2, hi2 ⟩
      step as ⟨ zeta, hzc, hz ⟩
      step as ⟨ i3, hi3 ⟩
      have hib : i3.val * b.val = 2 * len.val * b.val := by rw [hi3]
      step as ⟨ i4, hi4 ⟩
      step as ⟨ h, hhc, hh ⟩
      step as ⟨ b1, hb1 ⟩
      refine ⟨by omega, hhc, ?_, by omega⟩
      rw [hb1]
      apply hs.next
      rw [hi4, hib, hz, show i2.val = 2 * blocks.val - 1 - b.val by omega] at hh
      exact hh
    · rename_i hge
      have : b.val = blocks.val := by scalar_tac
      simpa [this] using ⟨hg, this ▸ hs⟩
  · exact ⟨by simp, hf, by simp [LayerStep]⟩

@[step]
theorem scale_spec (f : Coeffs) (c : FieldElement) (hf : Canon f) (hc : Canonical c) :
    ntt.scale f c ⦃ g => Canon g ∧ ∀ k < 256, co g k = co f k * toF c ⦄ := by
  unfold ntt.scale ntt.scale_loop
  have hN : ntt.N.val = 256 := by simp [ntt.N]
  apply loop.spec_decr_nat (measure := fun (_, j) => 256 - j.val)
    (inv := fun (g, j) => j.val ≤ 256 ∧ Canon g ∧
      (∀ k < j.val, co g k = co f k * toF c) ∧ ∀ k, j.val ≤ k → co g k = co f k)
  · rintro ⟨g, j⟩ ⟨hj, hg, h1, h2⟩
    simp only [ntt.scale_loop.body]
    split
    · rename_i hlt
      have hlt : j.val < 256 := by scalar_tac
      step as ⟨ x, hxc, hx ⟩
      step as ⟨ y, hyc, hy ⟩
      step as ⟨ g1, hg1 ⟩
      step as ⟨ j1, hj1 ⟩
      subst hg1
      refine ⟨by omega, hg.set j hlt hyc, ?_, ?_, by omega⟩
      · intro k hk
        rw [co_set _ _ _ hlt]
        split
        · subst k; rw [hy, hx, h2 _ (le_refl _)]
        · exact h1 k (by omega)
      · intro k hk
        rw [co_set _ _ _ hlt, ite_eq_right (by omega)]
        exact h2 k (by omega)
    · rename_i hge
      have : j.val = 256 := by scalar_tac
      have done : Canon g ∧ ∀ k < 256, co g k = co f k * toF c :=
        ⟨hg, fun k hk => h1 k (by omega)⟩
      simpa using done
  · exact ⟨by simp, hf, by simp, by simp⟩

/-! ## Each inverse layer undoes a forward layer, up to a factor of 2 -/

theorem split_index {len blocks k : Nat} (h : 2 * len * blocks = 256) (hk : k < 256) :
    ∃ b < blocks, ∃ r < len, k = 2 * len * b + r ∨ k = 2 * len * b + len + r := by
  have hpos : 0 < 2 * len := by
    rcases Nat.eq_zero_or_pos (2 * len) with h0 | h0
    · simp [h0] at h
    · exact h0
  have hd := Nat.div_add_mod k (2 * len)
  have hm := Nat.mod_lt k hpos
  refine ⟨k / (2 * len), Nat.div_lt_of_lt_mul (by omega), ?_⟩
  by_cases hr : k % (2 * len) < len
  · exact ⟨k % (2 * len), hr, Or.inl (by omega)⟩
  · exact ⟨k % (2 * len) - len, by omega, Or.inr (by omega)⟩

/-- The table entries used by matching forward and inverse blocks multiply to `-1`. -/
def Paired (blocks : Nat) : Prop := ∀ b < blocks, tbl (2 * blocks - 1 - b) * tbl (blocks + b) = -1

theorem inv_after_fwd {f g g' h : Coeffs} {blocks len : Nat} {c : F}
    (hbl : 2 * len * blocks = 256) (hp : Paired blocks) (h1 : FwdLayer f g blocks len)
    (hc : ∀ k < 256, co g' k = c * co g k) (h2 : InvLayer g' h blocks len) :
    ∀ k < 256, co h k = 2 * c * co f k := by
  intro k hk
  obtain ⟨b, hb, r, hr, hk'⟩ := split_index hbl hk
  have hle : 2 * len * (b + 1) ≤ 2 * len * blocks := Nat.mul_le_mul_left _ (by omega)
  rw [hbl, Nat.mul_add, Nat.mul_one] at hle
  obtain ⟨f1, f2⟩ := h1.1 b hb r hr
  obtain ⟨i1, i2⟩ := h2.1 b hb r hr
  have hz := hp b hb
  rw [hc _ (by omega), hc _ (by omega), f1, f2] at i1 i2
  rcases hk' with rfl | rfl
  · rw [i1]; ring
  · rw [i2]; linear_combination (-2 * c * co f (2 * len * b + len + r)) * hz

theorem fwd_after_inv {f g g' h : Coeffs} {blocks len : Nat} {c : F}
    (hbl : 2 * len * blocks = 256) (hp : Paired blocks) (h1 : InvLayer f g blocks len)
    (hc : ∀ k < 256, co g' k = c * co g k) (h2 : FwdLayer g' h blocks len) :
    ∀ k < 256, co h k = 2 * c * co f k := by
  intro k hk
  obtain ⟨b, hb, r, hr, hk'⟩ := split_index hbl hk
  have hle : 2 * len * (b + 1) ≤ 2 * len * blocks := Nat.mul_le_mul_left _ (by omega)
  rw [hbl, Nat.mul_add, Nat.mul_one] at hle
  obtain ⟨f1, f2⟩ := h1.1 b hb r hr
  obtain ⟨i1, i2⟩ := h2.1 b hb r hr
  have hz := hp b hb
  rw [hc _ (by omega), hc _ (by omega), f1, f2] at i1 i2
  rcases hk' with rfl | rfl
  · rw [i1]
    linear_combination
      (c * (co f (2 * len * b + len + r) - co f (2 * len * b + r))) * hz
  · rw [i2]
    linear_combination
      (-c * (co f (2 * len * b + len + r) - co f (2 * len * b + r))) * hz

/-! ## The layers together compute the FIPS 203 formula -/

/-- The root attached to node `i` of the NTT's binary tree: block `b` of a pass with
`B` blocks is node `B + b`, and holds `f mod (X^len - root (B + b))`. -/
def root (i : Nat) : F :=
  if i = 1 then -1 else if i % 2 = 0 then tbl (i / 2) else -tbl (i / 2)

theorem tbl_sq : ∀ i < 128, 1 ≤ i → tbl i ^ 2 = root i := by
  unfold root tbl toF ntt.ZETAS
  decide +kernel

/-- `g` holds the remainders of `f` after splitting into `blocks` blocks of `len`. -/
def Reduced (f g : Coeffs) (blocks len : Nat) : Prop :=
  ∀ b < blocks, ∀ r < len,
    co g (len * b + r) = ∑ m ∈ Finset.range blocks, co f (len * m + r) * root (blocks + b) ^ m

theorem sum_even_odd (h : Nat → F) (n : Nat) :
    ∑ m ∈ Finset.range (2 * n), h m = ∑ m ∈ Finset.range n, (h (2 * m) + h (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

theorem Reduced.next {f g h : Coeffs} {blocks len : Nat} (hb0 : 1 ≤ blocks) (hb1 : blocks ≤ 64)
    (hr : Reduced f g blocks (2 * len)) (hl : FwdLayer g h blocks len) :
    Reduced f h (2 * blocks) len := by
  intro b hb r hrl
  have hd := Nat.div_add_mod b 2
  have hbb : b / 2 < blocks := by omega
  obtain ⟨l1, l2⟩ := hl.1 (b / 2) hbb r hrl
  have e1 := hr (b / 2) hbb r (by omega)
  have e2 := hr (b / 2) hbb (len + r) (by omega)
  rw [← Nat.add_assoc] at e2
  have hsq := tbl_sq (blocks + b / 2) (by omega) (by omega)
  rw [sum_even_odd]
  rw [e1, e2] at l1 l2
  simp only [← hsq, ← pow_mul] at l1 l2
  have i1 (m : Nat) : len * (2 * m) + r = 2 * len * m + r := by ring
  have i2 (m : Nat) : len * (2 * m + 1) + r = 2 * len * m + (len + r) := by ring
  simp only [i1, i2]
  rcases Nat.mod_two_eq_zero_or_one b with h0 | h0
  · have hroot : root (2 * blocks + b) = tbl (blocks + b / 2) := by
      unfold root
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    rw [hroot, show len * b + r = 2 * len * (b / 2) + r by
      conv_lhs => rw [show b = 2 * (b / 2) by omega]
      ring, l1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · have hroot : root (2 * blocks + b) = -tbl (blocks + b / 2) := by
      unfold root
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 2; omega
    rw [hroot, show len * b + r = 2 * len * (b / 2) + len + r by
      conv_lhs => rw [show b = 2 * (b / 2) + 1 by omega]
      ring, l2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      rw [pow_succ, pow_mul, pow_mul, neg_sq]; ring

/-- `BitRev7` of FIPS 203: reverses the 7 bits of `i`. -/
def bitRev7 (i : Nat) : Nat :=
  (List.range 7).foldl (fun acc j => 2 * acc + i / 2 ^ j % 2) 0

theorem root_leaf : ∀ i < 128, root (128 + i) = (17 : F) ^ (2 * bitRev7 i + 1) := by
  unfold root tbl toF ntt.ZETAS bitRev7
  decide +kernel

theorem inverse_of_128 : Canonical ntt.INVERSE_OF_128 ∧ 128 * toF ntt.INVERSE_OF_128 = 1 := by
  unfold Canonical toF ntt.INVERSE_OF_128
  decide +kernel

theorem paired : Paired 1 ∧ Paired 2 ∧ Paired 4 ∧ Paired 8 ∧ Paired 16 ∧ Paired 32 ∧
    Paired 64 := by
  unfold Paired tbl toF ntt.ZETAS
  decide +kernel

/-- Canonical arrays that stand for the same field elements are equal. -/
theorem ext_co {f g : Coeffs} (hf : Canon f) (hg : Canon g) (h : ∀ k < 256, co f k = co g k) :
    f = g := by
  have lf := len256 f
  have lg := len256 g
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by omega)
  intro k h1 h2
  have hk := h k (by omega)
  have cf := hf k (by omega)
  have cg := hg k (by omega)
  unfold Canonical at cf cg
  unfold co toF at hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt cf, Nat.mod_eq_of_lt cg] at hk
  simp only [getElem!_pos, h1, h2] at hk
  exact UScalar.eq_of_val_eq hk

/-! ## Main theorems -/

/-- The NTT as FIPS 203 (section 4.3) defines it:
`f̂[2i + p] = ∑ m < 128, f[2m + p] * 17 ^ ((2 * BitRev7(i) + 1) * m)` for `p ∈ {0, 1}`. -/
def IsNtt (f fHat : Coeffs) : Prop :=
  ∀ i < 128, ∀ p < 2, co fHat (2 * i + p) =
    ∑ m ∈ Finset.range 128, co f (2 * m + p) * (17 : F) ^ ((2 * bitRev7 i + 1) * m)

/-- `ntt` never panics and computes the NTT. -/
theorem ntt_spec (f : ntt.Polynomial) (hf : Canon f) :
    ntt.Polynomial.ntt f ⦃ g => Canon g ∧ IsNtt f g ⦄ := by
  unfold ntt.Polynomial.ntt
  step as ⟨ f1, c1, h1 ⟩
  step as ⟨ f2, c2, h2 ⟩
  step as ⟨ f3, c3, h3 ⟩
  step as ⟨ f4, c4, h4 ⟩
  step as ⟨ f5, c5, h5 ⟩
  step as ⟨ f6, c6, h6 ⟩
  step as ⟨ f7, c7, h7 ⟩
  refine ⟨c7, ?_⟩
  have r0 : Reduced f f 1 (2 * 128) := by
    intro b hb r hr
    simp [show b = 0 by omega]
  have r1 := r0.next (by omega) (by omega) h1
  have r2 := Reduced.next (len := 64) (by omega) (by omega) r1 h2
  have r3 := Reduced.next (len := 32) (by omega) (by omega) r2 h3
  have r4 := Reduced.next (len := 16) (by omega) (by omega) r3 h4
  have r5 := Reduced.next (len := 8) (by omega) (by omega) r4 h5
  have r6 := Reduced.next (len := 4) (by omega) (by omega) r5 h6
  have r7 := Reduced.next (len := 2) (by omega) (by omega) r6 h7
  intro i hi p hp
  have := r7 i hi p hp
  rw [this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show 2 * 64 + i = 128 + i by omega, root_leaf i hi, ← pow_mul]

theorem scaled_eq {f g h : Coeffs} {c : F} (hf : Canon f) (hh : Canon h) (hc : c = 128)
    (h1 : ∀ k < 256, co g k = c * co f k)
    (h2 : ∀ k < 256, co h k = co g k * toF ntt.INVERSE_OF_128) : h = f := by
  apply ext_co hh hf
  intro k hk
  rw [h2 k hk, h1 k hk, hc]
  linear_combination co f k * inverse_of_128.2

/-- `inverse_ntt` never panics and undoes `ntt` exactly. -/
theorem inverse_ntt_ntt (f : ntt.Polynomial) (hf : Canon f) :
    (do let g ← ntt.Polynomial.ntt f; ntt.NttPolynomial.inverse_ntt g) ⦃ h => h = f ⦄ := by
  obtain ⟨p1, p2, p4, p8, p16, p32, p64⟩ := paired
  have hc := inverse_of_128.1
  unfold ntt.Polynomial.ntt ntt.NttPolynomial.inverse_ntt
  step as ⟨ f1, c1, h1 ⟩
  step as ⟨ f2, c2, h2 ⟩
  step as ⟨ f3, c3, h3 ⟩
  step as ⟨ f4, c4, h4 ⟩
  step as ⟨ f5, c5, h5 ⟩
  step as ⟨ f6, c6, h6 ⟩
  step as ⟨ f7, c7, h7 ⟩
  step as ⟨ g6, d6, i6 ⟩
  step as ⟨ g5, d5, i5 ⟩
  step as ⟨ g4, d4, i4 ⟩
  step as ⟨ g3, d3, i3 ⟩
  step as ⟨ g2, d2, i2 ⟩
  step as ⟨ g1, d1, i1 ⟩
  step as ⟨ g0, d0, i0 ⟩
  step as ⟨ h, hh, hs ⟩
  have s6 := inv_after_fwd (c := 1) rfl p64 h7 (by simp) i6
  have s5 := inv_after_fwd rfl p32 h6 s6 i5
  have s4 := inv_after_fwd rfl p16 h5 s5 i4
  have s3 := inv_after_fwd rfl p8 h4 s4 i3
  have s2 := inv_after_fwd rfl p4 h3 s3 i2
  have s1 := inv_after_fwd rfl p2 h2 s2 i1
  have s0 := inv_after_fwd rfl p1 h1 s1 i0
  exact scaled_eq hf hh (by norm_num) s0 hs

/-- `ntt` undoes `inverse_ntt` exactly, and neither panics. -/
theorem ntt_inverse_ntt (g : ntt.NttPolynomial) (hg : Canon g) :
    (do let f ← ntt.NttPolynomial.inverse_ntt g; ntt.Polynomial.ntt f) ⦃ h => h = g ⦄ := by
  obtain ⟨p1, p2, p4, p8, p16, p32, p64⟩ := paired
  have hc := inverse_of_128.1
  unfold ntt.Polynomial.ntt ntt.NttPolynomial.inverse_ntt
  step as ⟨ g6, d6, i6 ⟩
  step as ⟨ g5, d5, i5 ⟩
  step as ⟨ g4, d4, i4 ⟩
  step as ⟨ g3, d3, i3 ⟩
  step as ⟨ g2, d2, i2 ⟩
  step as ⟨ g1, d1, i1 ⟩
  step as ⟨ g0, d0, i0 ⟩
  step as ⟨ f, cf, hs ⟩
  step as ⟨ f1, c1, h1 ⟩
  step as ⟨ f2, c2, h2 ⟩
  step as ⟨ f3, c3, h3 ⟩
  step as ⟨ f4, c4, h4 ⟩
  step as ⟨ f5, c5, h5 ⟩
  step as ⟨ f6, c6, h6 ⟩
  step as ⟨ f7, c7, h7 ⟩
  have s0 : ∀ k < 256, co f k = toF ntt.INVERSE_OF_128 * co g0 k :=
    fun k hk => by rw [hs k hk, mul_comm]
  have s1 := fwd_after_inv rfl p1 i0 s0 h1
  have s2 := fwd_after_inv rfl p2 i1 s1 h2
  have s3 := fwd_after_inv rfl p4 i2 s2 h3
  have s4 := fwd_after_inv rfl p8 i3 s3 h4
  have s5 := fwd_after_inv rfl p16 i4 s4 h5
  have s6 := fwd_after_inv rfl p32 i5 s5 h6
  have s7 := fwd_after_inv rfl p64 i6 s6 h7
  apply ext_co c7 hg
  intro k hk
  rw [s7 k hk]
  linear_combination co g k * inverse_of_128.2

end mlkem_field

#print axioms mlkem_field.FieldElement.add_spec
#print axioms mlkem_field.FieldElement.sub_spec
#print axioms mlkem_field.FieldElement.mul_spec
#print axioms mlkem_field.ntt_spec
#print axioms mlkem_field.inverse_ntt_ntt
#print axioms mlkem_field.ntt_inverse_ntt
