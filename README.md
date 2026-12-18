# Verified Rust for post-quantum cryptography on Embassy: a proof of concept

This repository takes a piece of **ML-KEM** (FIPS 203, the post-quantum key
exchange), writes it in ordinary safe Rust, **proves it correct in Lean**, and
runs that same crate on an **ESP32-H2** under [Embassy](https://embassy.dev).

The piece is polynomial multiplication: arithmetic modulo 3329, the
number-theoretic transform (NTT), its inverse, and multiplication in the NTT
domain. It is a building block of ML-KEM, **not a verified ML-KEM**.

```mermaid
flowchart LR
    R["mlkem-field<br/>safe no_std Rust"]
    R -->|Charon + Aeneas| G["MlkemField.lean<br/>generated"]
    G --> P["Specs and proofs<br/>checked by Lean"]
    R -->|rustc| E["Embassy app<br/>on the ESP32-H2"]
```

There is one copy of the Rust code. The proofs and the firmware both start
from it.

## What is proved

For every input whose coefficients are below 3329, which the `FieldElement`
type guarantees in Rust:

| Rust | Theorem | What it says |
|---|---|---|
| `FieldElement::add`, `sub`, `mul` | `add_spec`, `sub_spec`, `mul_spec` | The exact result modulo 3329, always in range |
| `Polynomial::ntt` | `ntt_spec` | The NTT as FIPS 203 section 4.3 defines it |
| `NttPolynomial::inverse_ntt` | `inverse_ntt_ntt`, `ntt_inverse_ntt` | Undoes `ntt`, and is undone by it |
| `NttPolynomial::multiply` | `multiply_spec` | FIPS 203 Algorithms 11 and 12 |
| All three together | `multiply_through_ntt` | Exactly `f * g` modulo `X^256 + 1` |

Each theorem also says that the code **never panics**: no overflow and no index
out of bounds. `toPoly_mul` restates the last one with mathlib's own
polynomials.

A specification looks like this. `⦃ r => … ⦄` means "returns normally, with a
result `r` such that":

```lean
theorem FieldElement.mul_spec (a b : FieldElement) (ha : Canonical a) (hb : Canonical b) :
    FieldElement.mul a b ⦃ r => Canonical r ∧ r.val = (a.val * b.val) % 3329 ⦄
```

## What is trusted

The proofs contain no `sorry`, and depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). The build prints this with
`#print axioms`. The following is still trusted, not proved:

- **Charon and Aeneas**, which translate the Rust to Lean, and Aeneas's models
  of Rust's integers and arrays.
- **Lean's kernel.**
- **The specifications.** Lean checks that the code meets them. Only a reader
  can check that they say what FIPS 203 says: see `IsNtt`, `bitRev7`,
  `PairProduct` and `negacyclic`.
- **rustc and LLVM**, which compile the Rust for the chip.
- **Everything else in the firmware**: Embassy, esp-hal and the hardware. They
  contain `unsafe` code, and a bug there could corrupt the crate's memory.

### Timing is measured, not proved

The proofs say that the results are right, not how long they take. The code
avoids branches on coefficient values, but a compiler can put them back. So the
demo times `ntt`, `inverse_ntt` and `multiply` on very different inputs, and
fails if any of them differs by even one CPU cycle from a control run in which
every input is the same.

That is evidence for one compiler version, one set of flags and one chip:
**rerun it after any upgrade.** It doesn't cover power or electromagnetic side
channels. Comparing values with `==` may also take a variable time, so don't
use it on secrets.

### Why test code that is already proved?

The proofs are about the Rust source, for all inputs. The tests exercise what
the proofs trust: the translation, the compiler and the chip. They are
evidence, not proof.

- **On the host**, `cargo test` checks the field operations on every pair of
  elements, and the NTT and the product against slow, direct versions.
- **On the chip**, the demo repeats those comparisons with the compiled
  firmware while a second Embassy task keeps running, times each operation, and
  runs the timing check above.

## Safe code only

The verified crate is `#![forbid(unsafe_code)]`, `no_std` and allocation-free.
Aeneas handles a subset of safe Rust, and this code stays inside it: arrays,
`while` loops and plain functions. `unsafe` stays in Embassy, the HAL and the
demo's cycle counter, and the crate only sees arrays passed to it.

## Try it

**Test the Rust** (stable Rust only):

```sh
cargo test
```

**Check the proofs.** Install [elan](https://github.com/leanprover/elan). It
picks the Lean version from `lean/lean-toolchain`. The first run downloads
mathlib, and the folder grows to about 7 GB.

```sh
cd lean
lake exe cache get
lake build
```

**Run it on an ESP32-H2.** Install
[espflash](https://github.com/esp-rs/espflash) and connect the board. This
replaces the firmware on it.

```sh
rustup target add riscv32imac-unknown-none-elf
cd apps/esp32h2
cargo run --release
```

It prints timings, then each check, then `PASS` or `FAIL`.

## Changing the Rust code

The generated `lean/MlkemField.lean` is committed, so checking the proofs
doesn't need Aeneas. After changing the Rust, regenerate it and rebuild the
proofs:

```sh
(cd crates/mlkem-field && charon cargo --preset=aeneas)
aeneas -backend lean crates/mlkem-field/mlkem_field.llbc -dest lean
(cd lean && lake build)
```

If the change broke something that is specified, a proof stops checking. A
harmless rewrite can also need its proof adjusted.

<details>
<summary>Building Aeneas and Charon from source</summary>

Needs rustup and opam. Aeneas must be at the commit that `lean/lakefile.toml`
pins, and it names the Charon commit it needs.

```sh
rustup toolchain install nightly-2026-11-25 --profile minimal \
  -c rustc-dev -c llvm-tools -c rust-src -c miri -c rustfmt -c clippy

git clone https://github.com/AeneasVerif/aeneas && cd aeneas
git checkout ab0f2177190919e93e9ad19ede397c239ab229eb
git clone --recurse-submodules https://github.com/AeneasVerif/charon
(cd charon && git checkout "$(tail -1 ../charon-pin)" && git submodule update --init --recursive)

opam switch create 5.3.0 && eval $(opam env --switch=5.3.0)
opam install ./src --deps-only --with-test
(cd charon && opam install . --deps-only --with-test && make build-charon-rust)
make
```

Then put `aeneas/bin` and `aeneas/charon/bin` on your `PATH`.

</details>

## Repository layout

```text
crates/mlkem-field/          The verified crate
  src/lib.rs                 Arithmetic modulo 3329
  src/ntt.rs                 NTT, inverse NTT, multiplication
lean/
  MlkemField.lean            Generated by Aeneas. Do not edit
  MlkemFieldProofs.lean      Field arithmetic
  NttProofs.lean             NTT and inverse NTT
  MultiplyProofs.lean        Multiplication, and the main theorem
apps/esp32h2/                Embassy demo for the ESP32-H2
```

Versions: Lean and mathlib 4.36.0 · Aeneas `ab0f217` · esp-hal 1.3 ·
embassy-executor 0.10. The Lean side is pinned exactly, because the generated
code has to match the Aeneas library it imports.

## Related work

- [SymCrypt](https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/):
  Microsoft verifies its Rust ML-KEM and SHA-3 with the same tools, Aeneas and
  Lean, at production scale.
- [libcrux](https://github.com/cryspen/libcrux): Cryspen's cryptographic
  library, with an ML-KEM verified through hax and F*.

This project is much smaller. Its point is to show the whole path, from a
short `no_std` crate to a proof and a microcontroller, in code you can read in
one sitting.

**Still missing for ML-KEM:** compression and encoding, sampling, SHA-3 and
SHAKE, the K-PKE scheme, the key exchange itself, and the NIST test vectors.

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in this work by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms or
conditions.
