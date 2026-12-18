//! Arithmetic in the ML-KEM (FIPS 203) field: integers modulo `Q = 3329`.
//!
//! Safe, `no_std` and allocation-free, so that Aeneas can translate it to Lean
//! and the same code can run on a microcontroller.
#![no_std]
#![forbid(unsafe_code)]

mod ntt;

pub use ntt::{N, NttPolynomial, Polynomial};

/// The ML-KEM prime.
pub const Q: u16 = 3329;

/// `floor(2^24 / Q)`.
const BARRETT_MULTIPLIER: u64 = 5039;
const BARRETT_SHIFT: u32 = 24;

/// An integer modulo [`Q`], always stored as its canonical value in `0..Q`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldElement(u16);

impl FieldElement {
    /// Accepts `value` only if it is already canonical, that is, below [`Q`].
    pub const fn new(value: u16) -> Option<Self> {
        if value < Q { Some(Self(value)) } else { None }
    }

    /// The canonical value, in `0..Q`.
    pub const fn value(self) -> u16 {
        self.0
    }

    pub const fn add(self, rhs: Self) -> Self {
        Self(reduce_once(self.0 + rhs.0))
    }

    pub const fn sub(self, rhs: Self) -> Self {
        Self(reduce_once(self.0 + (Q - rhs.0)))
    }

    pub const fn mul(self, rhs: Self) -> Self {
        Self(barrett_reduce(self.0 as u32 * rhs.0 as u32))
    }
}

/// Reduces `x < 2 * Q` to `x mod Q`, without branching on `x`.
///
/// The mask comes from the sign of an `i32` because rustc compiled an earlier
/// `u16` version to a branch, which made the timing depend on `x`. The demo's
/// timing check guards against that coming back.
const fn reduce_once(x: u16) -> u16 {
    let difference = x as i32 - Q as i32;
    // All ones when negative, i.e. `x < Q`, and zero otherwise.
    let mask = difference >> 31;
    (difference + (mask & Q as i32)) as u16
}

/// Barrett reduction: `x mod Q` for any `x < 2^24`, which covers every product
/// of two field elements.
const fn barrett_reduce(x: u32) -> u16 {
    let quotient = ((x as u64 * BARRETT_MULTIPLIER) >> BARRETT_SHIFT) as u32;
    // `quotient` is the true quotient or one less, so this is below `2 * Q`.
    let remainder = x - quotient * (Q as u32);
    reduce_once(remainder as u16)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reduce_once_matches_remainder_on_its_whole_domain() {
        for x in 0..2 * Q {
            assert_eq!(reduce_once(x), x % Q);
        }
    }

    #[test]
    fn barrett_matches_remainder_on_its_whole_domain() {
        for x in 0..1u32 << 24 {
            assert_eq!(u32::from(barrett_reduce(x)), x % u32::from(Q));
        }
    }
}
