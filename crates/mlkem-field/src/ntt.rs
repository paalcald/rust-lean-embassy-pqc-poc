//! The number-theoretic transform of FIPS 203, section 4.3.

use crate::FieldElement;
use crate::FieldElement as Fe;

/// Number of coefficients in a polynomial.
pub const N: usize = 256;

/// A polynomial of degree below 256, lowest coefficient first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Polynomial(pub [FieldElement; N]);

/// A polynomial in the NTT domain: 128 polynomials of degree below 2.
///
/// A separate type, so the two representations can't be mixed up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NttPolynomial(pub [FieldElement; N]);

impl Polynomial {
    /// FIPS 203, Algorithm 9.
    pub fn ntt(self) -> NttPolynomial {
        let mut f = self.0;
        ntt_layer(&mut f, 1, 128);
        ntt_layer(&mut f, 2, 64);
        ntt_layer(&mut f, 4, 32);
        ntt_layer(&mut f, 8, 16);
        ntt_layer(&mut f, 16, 8);
        ntt_layer(&mut f, 32, 4);
        ntt_layer(&mut f, 64, 2);
        NttPolynomial(f)
    }
}

impl NttPolynomial {
    /// FIPS 203, Algorithm 11: the product in the NTT domain, pair by pair.
    pub fn multiply(&self, rhs: &Self) -> Self {
        let mut product = [FieldElement(0); N];
        let mut i = 0;
        while i < N / 2 {
            let (a0, a1) = (self.0[2 * i], self.0[2 * i + 1]);
            let (b0, b1) = (rhs.0[2 * i], rhs.0[2 * i + 1]);
            // FIPS 203, Algorithm 12: (a0 + a1 X)(b0 + b1 X) modulo X^2 - gamma.
            product[2 * i] = a0.mul(b0).add(a1.mul(b1).mul(gamma(i)));
            product[2 * i + 1] = a0.mul(b1).add(a1.mul(b0));
            i += 1;
        }
        Self(product)
    }

    /// FIPS 203, Algorithm 10.
    pub fn inverse_ntt(self) -> Polynomial {
        let mut f = self.0;
        inverse_ntt_layer(&mut f, 64, 2);
        inverse_ntt_layer(&mut f, 32, 4);
        inverse_ntt_layer(&mut f, 16, 8);
        inverse_ntt_layer(&mut f, 8, 16);
        inverse_ntt_layer(&mut f, 4, 32);
        inverse_ntt_layer(&mut f, 2, 64);
        inverse_ntt_layer(&mut f, 1, 128);
        scale(&mut f, INVERSE_OF_128);
        Polynomial(f)
    }
}

/// `17^(2 * BitRev7(i) + 1) mod Q`, for `i < 128`.
fn gamma(i: usize) -> FieldElement {
    let zeta = ZETAS[64 + i / 2];
    if i % 2 == 1 {
        FieldElement(0).sub(zeta)
    } else {
        zeta
    }
}

/// Splits each of `blocks` blocks of `2 * len` coefficients into two halves.
fn ntt_layer(f: &mut [FieldElement; N], blocks: usize, len: usize) {
    let mut block = 0;
    while block < blocks {
        ntt_block(f, 2 * len * block, len, ZETAS[blocks + block]);
        block += 1;
    }
}

fn ntt_block(f: &mut [FieldElement; N], start: usize, len: usize, zeta: FieldElement) {
    let mut j = 0;
    while j < len {
        let low = f[start + j];
        let t = zeta.mul(f[start + len + j]);
        f[start + j] = low.add(t);
        f[start + len + j] = low.sub(t);
        j += 1;
    }
}

/// Undoes [`ntt_layer`], up to a factor of 2.
fn inverse_ntt_layer(f: &mut [FieldElement; N], blocks: usize, len: usize) {
    let mut block = 0;
    while block < blocks {
        let zeta = ZETAS[2 * blocks - 1 - block];
        inverse_ntt_block(f, 2 * len * block, len, zeta);
        block += 1;
    }
}

fn inverse_ntt_block(f: &mut [FieldElement; N], start: usize, len: usize, zeta: FieldElement) {
    let mut j = 0;
    while j < len {
        let low = f[start + j];
        let high = f[start + len + j];
        f[start + j] = low.add(high);
        f[start + len + j] = zeta.mul(high.sub(low));
        j += 1;
    }
}

fn scale(f: &mut [FieldElement; N], factor: FieldElement) {
    let mut j = 0;
    while j < N {
        f[j] = f[j].mul(factor);
        j += 1;
    }
}

/// `128^-1 mod Q`: the seven inverse layers multiply by 2 each.
const INVERSE_OF_128: FieldElement = FieldElement(3303);

/// `ZETAS[i] = 17^BitRev7(i) mod Q` (FIPS 203, appendix A).
#[rustfmt::skip]
const ZETAS: [Fe; 128] = [
    Fe(1), Fe(1729), Fe(2580), Fe(3289), Fe(2642), Fe(630), Fe(1897), Fe(848),
    Fe(1062), Fe(1919), Fe(193), Fe(797), Fe(2786), Fe(3260), Fe(569), Fe(1746),
    Fe(296), Fe(2447), Fe(1339), Fe(1476), Fe(3046), Fe(56), Fe(2240), Fe(1333),
    Fe(1426), Fe(2094), Fe(535), Fe(2882), Fe(2393), Fe(2879), Fe(1974), Fe(821),
    Fe(289), Fe(331), Fe(3253), Fe(1756), Fe(1197), Fe(2304), Fe(2277), Fe(2055),
    Fe(650), Fe(1977), Fe(2513), Fe(632), Fe(2865), Fe(33), Fe(1320), Fe(1915),
    Fe(2319), Fe(1435), Fe(807), Fe(452), Fe(1438), Fe(2868), Fe(1534), Fe(2402),
    Fe(2647), Fe(2617), Fe(1481), Fe(648), Fe(2474), Fe(3110), Fe(1227), Fe(910),
    Fe(17), Fe(2761), Fe(583), Fe(2649), Fe(1637), Fe(723), Fe(2288), Fe(1100),
    Fe(1409), Fe(2662), Fe(3281), Fe(233), Fe(756), Fe(2156), Fe(3015), Fe(3050),
    Fe(1703), Fe(1651), Fe(2789), Fe(1789), Fe(1847), Fe(952), Fe(1461), Fe(2687),
    Fe(939), Fe(2308), Fe(2437), Fe(2388), Fe(733), Fe(2337), Fe(268), Fe(641),
    Fe(1584), Fe(2298), Fe(2037), Fe(3220), Fe(375), Fe(2549), Fe(2090), Fe(1645),
    Fe(1063), Fe(319), Fe(2773), Fe(757), Fe(2099), Fe(561), Fe(2466), Fe(2594),
    Fe(2804), Fe(1092), Fe(403), Fe(1026), Fe(1143), Fe(2150), Fe(2775), Fe(886),
    Fe(1722), Fe(1212), Fe(1874), Fe(1029), Fe(2110), Fe(2935), Fe(885), Fe(2154),
];
