use mlkem_field::{FieldElement, Q};

#[test]
fn only_canonical_values_are_accepted() {
    for value in 0..=u16::MAX {
        assert_eq!(
            FieldElement::new(value).map(FieldElement::value),
            (value < Q).then_some(value)
        );
    }
}

/// Every pair of field elements, against ordinary integer arithmetic.
#[test]
fn operations_match_integer_arithmetic_for_every_pair() {
    let q = u32::from(Q);
    for a in 0..Q {
        for b in 0..Q {
            let (x, y) = (FieldElement::new(a).unwrap(), FieldElement::new(b).unwrap());
            let (a, b) = (u32::from(a), u32::from(b));
            assert_eq!(u32::from(x.add(y).value()), (a + b) % q);
            assert_eq!(u32::from(x.sub(y).value()), (a + q - b) % q);
            assert_eq!(u32::from(x.mul(y).value()), a * b % q);
        }
    }
}
