use mlkem_field::{FieldElement, N, NttPolynomial, Polynomial, Q};

const ZETA: u32 = 17;

fn polynomial(coefficient: impl Fn(usize) -> u32) -> Polynomial {
    Polynomial(std::array::from_fn(|i| {
        FieldElement::new((coefficient(i) % u32::from(Q)) as u16).unwrap()
    }))
}

/// Small deterministic generator (an LCG), enough to vary the test inputs.
fn samples(count: u32) -> impl Iterator<Item = Polynomial> {
    (0..count).map(|seed| {
        let state = std::cell::Cell::new(seed);
        polynomial(|_| {
            state.set(
                state
                    .get()
                    .wrapping_mul(1_664_525)
                    .wrapping_add(1_013_904_223),
            );
            state.get() >> 16
        })
    })
}

/// All 256 unit polynomials. The NTT is linear, so these determine it.
fn basis() -> impl Iterator<Item = Polynomial> {
    (0..N).map(|k| polynomial(move |i| u32::from(i == k)))
}

fn power(base: u32, exponent: u32) -> u32 {
    (0..exponent).fold(1, |product, _| product * base % u32::from(Q))
}

/// The definition: reduce `f` modulo `X^2 - zeta^(2 * BitRev7(i) + 1)` for each `i`.
fn slow_ntt(f: &Polynomial) -> NttPolynomial {
    let q = u32::from(Q);
    let mut out = [FieldElement::new(0).unwrap(); N];
    for i in 0..128u8 {
        let root = power(ZETA, 2 * u32::from(i.reverse_bits() >> 1) + 1);
        for parity in 0..2 {
            // Horner's rule, highest coefficient first.
            let value = (0..128).rev().fold(0, |sum, m| {
                (sum * root + u32::from(f.0[2 * m + parity].value())) % q
            });
            out[2 * usize::from(i) + parity] = FieldElement::new(value as u16).unwrap();
        }
    }
    NttPolynomial(out)
}

#[test]
fn ntt_matches_the_definition() {
    for f in basis().chain(samples(200)) {
        assert_eq!(f.ntt(), slow_ntt(&f));
    }
}

#[test]
fn inverse_ntt_undoes_ntt() {
    for f in basis().chain(samples(2000)) {
        assert_eq!(f.ntt().inverse_ntt(), f);
    }
}

#[test]
fn ntt_undoes_inverse_ntt() {
    for f in basis().chain(samples(2000)) {
        let f_hat = NttPolynomial(f.0);
        assert_eq!(f_hat.inverse_ntt().ntt(), f_hat);
    }
}

/// The definition: multiply out, then replace `X^256` by `-1`.
fn schoolbook(f: &Polynomial, g: &Polynomial) -> Polynomial {
    let q = u32::from(Q);
    let mut out = [0; N];
    for i in 0..N {
        for j in 0..N {
            let term = u32::from(f.0[i].value()) * u32::from(g.0[j].value()) % q;
            let signed = if i + j < N { term } else { q - term };
            out[(i + j) % N] = (out[(i + j) % N] + signed) % q;
        }
    }
    polynomial(|i| out[i])
}

#[test]
fn multiplying_through_the_ntt_matches_schoolbook() {
    let inputs: Vec<_> = basis().step_by(15).chain(samples(20)).collect();
    for f in &inputs {
        for g in &inputs {
            let product = f.ntt().multiply(&g.ntt()).inverse_ntt();
            assert_eq!(product, schoolbook(f, g));
        }
    }
}
