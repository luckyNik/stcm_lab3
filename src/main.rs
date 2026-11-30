use rand::Rng;
use std::hint::black_box;
use std::time::Instant;

// generator p(x) = x^239 + x^15 + x^2 + x + 1,
const P_TERMS: [usize; 5] = [239, 15, 2, 1, 0];
const M: usize = P_TERMS[0];

const LIMBS: usize = M.div_ceil(64);
const WIDE_LIMBS: usize = 2 * LIMBS;
const TOP_LIMB_MASK: u64 = u64::MAX >> (LIMBS * 64 - M);

// polynomial basis, little-endian, bits M and above are always zero
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct GfElement {
    limbs: [u64; LIMBS],
}

fn get_bit<const N: usize>(a: &[u64; N], i: usize) -> bool {
    (a[i / 64] >> (i % 64)) & 1 == 1
}

fn set_bit<const N: usize>(a: &mut [u64; N], i: usize) {
    a[i / 64] |= 1 << (i % 64);
}

fn bit_length<const N: usize>(a: &[u64; N]) -> usize {
    for i in (0..N).rev() {
        if a[i] != 0 {
            return i * 64 + (64 - a[i].leading_zeros() as usize);
        }
    }
    0
}

fn shift_left<const N: usize>(a: &[u64; N], bits: usize) -> [u64; N] {
    let limb_shift = bits / 64;
    let bit_shift = bits % 64;
    let mut result = [0u64; N];

    for i in limb_shift..N {
        let source = i - limb_shift;
        result[i] = a[source] << bit_shift;
        if bit_shift != 0 && source > 0 {
            result[i] |= a[source - 1] >> (64 - bit_shift);
        }
    }
    result
}

fn shift_right<const N: usize>(a: &[u64; N], bits: usize) -> [u64; N] {
    let limb_shift = bits / 64;
    let bit_shift = bits % 64;
    let mut result = [0u64; N];

    for i in 0..N.saturating_sub(limb_shift) {
        let source = i + limb_shift;
        result[i] = a[source] >> bit_shift;
        if bit_shift != 0 && source + 1 < N {
            result[i] |= a[source + 1] << (64 - bit_shift);
        }
    }
    result
}

fn xor_assign<const N: usize>(a: &mut [u64; N], b: &[u64; N]) {
    for i in 0..N {
        a[i] ^= b[i];
    }
}

fn generator_to_string() -> String {
    let terms: Vec<String> = P_TERMS
        .iter()
        .map(|&term| match term {
            0 => "1".to_string(),
            1 => "x".to_string(),
            _ => format!("x^{term}"),
        })
        .collect();
    terms.join(" + ")
}


fn zero_gf() -> GfElement {
    GfElement { limbs: [0; LIMBS] }
}

fn one_gf() -> GfElement {
    let mut limbs = [0; LIMBS];
    limbs[0] = 1;
    GfElement { limbs }
}

fn add_gf(a: &GfElement, b: &GfElement) -> GfElement {
    let mut result = *a;
    xor_assign(&mut result.limbs, &b.limbs);
    result
}

fn clmul_u64(a: u64, b: u64) -> u128 {
    let mut result = 0u128;
    for i in 0..64 {
        if (b >> i) & 1 == 1 {
            result ^= (a as u128) << i;
        }
    }
    result
}

fn mult_poly(a: &GfElement, b: &GfElement) -> [u64; WIDE_LIMBS] {
    let mut product = [0u64; WIDE_LIMBS];
    for i in 0..LIMBS {
        for j in 0..LIMBS {
            let partial = clmul_u64(a.limbs[i], b.limbs[j]);
            product[i + j] ^= partial as u64;
            product[i + j + 1] ^= (partial >> 64) as u64;
        }
    }
    product
}

fn reduce_gf(wide: &[u64; WIDE_LIMBS]) -> GfElement {
    let mut c = *wide;
    loop {
        let high = shift_right(&c, M);
        if high == [0u64; WIDE_LIMBS] {
            break;
        }
        for term in P_TERMS {
            xor_assign(&mut c, &shift_left(&high, term));
        }
    }

    let mut limbs = [0u64; LIMBS];
    limbs.copy_from_slice(&c[..LIMBS]);
    GfElement { limbs }
}

fn mult_gf(a: &GfElement, b: &GfElement) -> GfElement {
    reduce_gf(&mult_poly(a, b))
}

fn spread_bits(x: u32) -> u64 {
    let mut x = x as u64;
    x = (x | (x << 16)) & 0x0000_FFFF_0000_FFFF;
    x = (x | (x << 8)) & 0x00FF_00FF_00FF_00FF;
    x = (x | (x << 4)) & 0x0F0F_0F0F_0F0F_0F0F;
    x = (x | (x << 2)) & 0x3333_3333_3333_3333;
    x = (x | (x << 1)) & 0x5555_5555_5555_5555;
    x
}

fn square_gf(a: &GfElement) -> GfElement {
    let mut spread = [0u64; WIDE_LIMBS];
    for i in 0..LIMBS {
        spread[2 * i] = spread_bits(a.limbs[i] as u32);
        spread[2 * i + 1] = spread_bits((a.limbs[i] >> 32) as u32);
    }
    reduce_gf(&spread)
}

fn trace_gf(a: &GfElement) -> u8 {
    let mut power = *a;
    let mut sum = *a;
    for _ in 1..M {
        power = square_gf(&power);
        sum = add_gf(&sum, &power);
    }

    if sum == zero_gf() {
        0
    } else if sum == one_gf() {
        1
    } else {
        unreachable!("trace must be 0 or 1")
    }
}

fn trace_mask_gf() -> GfElement {
    let mut mask = zero_gf();
    for i in 0..M {
        let mut basis = zero_gf();
        set_bit(&mut basis.limbs, i);
        if trace_gf(&basis) == 1 {
            set_bit(&mut mask.limbs, i);
        }
    }
    mask
}

fn trace_with_mask_gf(a: &GfElement, mask: &GfElement) -> u8 {
    let mut ones = 0;
    for i in 0..LIMBS {
        ones += (a.limbs[i] & mask.limbs[i]).count_ones();
    }
    (ones % 2) as u8
}

fn horner_exponentiation_gf(a: &GfElement, n: &[u64; LIMBS]) -> GfElement {
    let mut result = one_gf();
    for i in (0..bit_length(n)).rev() {
        result = square_gf(&result);
        if get_bit(n, i) {
            result = mult_gf(&result, a);
        }
    }
    result
}

fn inverse_fermat_gf(a: &GfElement) -> Option<GfElement> {
    if *a == zero_gf() {
        return None;
    }

    let mut result = *a;
    for _ in 0..M - 2 {
        result = mult_gf(&square_gf(&result), a);
    }
    Some(square_gf(&result))
}

fn gf_to_bits(a: &GfElement) -> String {
    (0..M)
        .rev()
        .map(|i| if get_bit(&a.limbs, i) { '1' } else { '0' })
        .collect()
}

fn bits_to_gf(bits: &str) -> Option<GfElement> {
    if bits.is_empty() || bits.len() > M {
        return None;
    }

    let mut result = zero_gf();
    for (i, byte) in bits.bytes().rev().enumerate() {
        match byte {
            b'0' => {}
            b'1' => set_bit(&mut result.limbs, i),
            _ => return None,
        }
    }
    Some(result)
}

fn random_gf(rng: &mut impl Rng) -> GfElement {
    let mut limbs: [u64; LIMBS] = std::array::from_fn(|_| rng.random());
    limbs[LIMBS - 1] &= TOP_LIMB_MASK;
    GfElement { limbs }
}

fn random_nonzero_gf(rng: &mut impl Rng) -> GfElement {
    loop {
        let a = random_gf(rng);
        if a != zero_gf() {
            return a;
        }
    }
}

fn random_exponent(rng: &mut impl Rng) -> [u64; LIMBS] {
    random_gf(rng).limbs
}

struct BenchmarkInput {
    a: GfElement,
    b: GfElement,
    product: [u64; WIDE_LIMBS],
    exponent: [u64; LIMBS],
    bits: String,
}

fn measure(name: &str, inputs: &[BenchmarkInput], mut f: impl FnMut(&BenchmarkInput)) {
    for input in inputs {
        f(input);
    }
    let started = Instant::now();
    for input in inputs {
        f(input);
    }
    let average = started.elapsed().as_nanos() as f64 / inputs.len() as f64;
    println!("{name:<34} {average:>12.1} ns/op");
}

fn main() {
    println!("GF(2^{M}), p(x) = {}\n", generator_to_string());

    let mut rng = rand::rng();
    let trace_mask = trace_mask_gf();

    let mut inputs = Vec::with_capacity(10_000);
    for _ in 0..10_000 {
        let a = random_nonzero_gf(&mut rng);
        let b = random_gf(&mut rng);
        inputs.push(BenchmarkInput {
            a,
            b,
            product: mult_poly(&a, &b),
            exponent: random_exponent(&mut rng),
            bits: gf_to_bits(&b),
        });
    }

    measure("Zero", &inputs, |_| {
        black_box(zero_gf());
    });
    measure("One", &inputs, |_| {
        black_box(one_gf());
    });
    measure("Addition", &inputs, |input| {
        black_box(add_gf(&input.a, &input.b));
    });
    measure("Multiplication", &inputs, |input| {
        black_box(mult_gf(&input.a, &input.b));
    });
    measure("  polynomial product only", &inputs, |input| {
        black_box(mult_poly(&input.a, &input.b));
    });
    measure("  reduction mod p(x) only", &inputs, |input| {
        black_box(reduce_gf(&input.product));
    });
    measure("Squaring", &inputs, |input| {
        black_box(square_gf(&input.a));
    });
    measure("Trace (definition)", &inputs[..1_000], |input| {
        black_box(trace_gf(&input.a));
    });
    measure("Trace (mask)", &inputs, |input| {
        black_box(trace_with_mask_gf(&input.a, &trace_mask));
    });
    measure("Exponentiation (Horner)", &inputs[..1_000], |input| {
        black_box(horner_exponentiation_gf(&input.a, &input.exponent));
    });
    measure("Inverse (Fermat)", &inputs[..1_000], |input| {
        black_box(inverse_fermat_gf(&input.a));
    });
    measure("Conversion to bit string", &inputs, |input| {
        black_box(gf_to_bits(&input.a));
    });
    measure("Conversion from bit string", &inputs, |input| {
        black_box(bits_to_gf(&input.bits));
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    // reference values computed in SageMath (sagecell.sagemath.org)
    const A: &str = "01101111101001000011010011010001101010000000011011010101011101110110001011011000010011001011010100101100001100110110101111010000100100000001010110100111101110101101010010001110011000100001000011110000001110100011110011001000100011101110011";
    const B: &str = "01001000100111110111111110000011101000110001001110110111100100110101001110001100000001101100010111111001100001101101000100001111110101000010010010111100010011111000101111000101111101010110100011001110101001100001111110010111000001101000001";
    const A_PLUS_B: &str = "00100111001110110100101101010010000010110001010101100010111001000011000101010100010010100111000011010101101101011011101011011111010001000011000100011011111101010101111101001011100101110111100000111110100111000010001101011111100010000110010";
    const A_TIMES_B: &str = "01111110011111000110100010101000001110101101001010111011010110100010110111000111001100001111010101111011101001010111101000111010000000110110111110000100011101011000111111100100011110100100110110101101110101000110111001001110100101111100000";
    const A_SQUARED: &str = "01100111001000101111111001111000001100110111100110110111001011000111111101101000000000000110110100011101110101111110101101101011010001000011110110010100011010000101000110011011010110111111011100110111000100101011101100111001001010100111101";
    const N: [u64; LIMBS] = [
        0x4A160F634228AEAE,
        0xC3200183D6C1E541,
        0xC7655C4124FDE630,
        0x00007C8E8FBFD62E,
    ];
    const A_POW_N: &str = "00100101000111101010101100000000100010000101011111001000101111000010010010010001110000011010100001011000011100010101011001111000000010100111000000011110010010001100111011100000100110101011010110001011111101101100001000011000001000010101100";
    const A_INVERSE: &str = "10100100011000111100010011000010101111101100000111110011000000001100001000101111101111010011010111100010011111100001110101100001100111000100001111001110011000101000011101001000110110011110011000011110101000100101001101101110010001101000000";

    fn x_power(i: usize) -> GfElement {
        let mut result = zero_gf();
        set_bit(&mut result.limbs, i);
        result
    }

    fn group_order() -> [u64; LIMBS] {
        let mut n = [u64::MAX; LIMBS];
        n[LIMBS - 1] = TOP_LIMB_MASK;
        n
    }

    #[test]
    fn test_bits_conversion() {
        assert_eq!(gf_to_bits(&zero_gf()), "0".repeat(M));
        assert_eq!(gf_to_bits(&one_gf()), "0".repeat(M - 1) + "1");
        assert_eq!(gf_to_bits(&x_power(1)), "0".repeat(M - 2) + "10");
        assert_eq!(gf_to_bits(&bits_to_gf(A).unwrap()), A);

        assert_eq!(bits_to_gf("101"), Some(add_gf(&x_power(2), &one_gf())));
        assert_eq!(bits_to_gf(&"1".repeat(M + 1)), None);
        assert_eq!(bits_to_gf("10201"), None);
    }

    #[test]
    fn test_add() {
        let a = bits_to_gf(A).unwrap();
        let b = bits_to_gf(B).unwrap();

        assert_eq!(add_gf(&a, &b), bits_to_gf(A_PLUS_B).unwrap());
        assert_eq!(add_gf(&a, &zero_gf()), a);
        assert_eq!(add_gf(&a, &a), zero_gf());
    }

    #[test]
    fn test_mult() {
        let a = bits_to_gf(A).unwrap();
        let b = bits_to_gf(B).unwrap();

        assert_eq!(mult_gf(&a, &b), bits_to_gf(A_TIMES_B).unwrap());
        assert_eq!(mult_gf(&a, &one_gf()), a);
        assert_eq!(mult_gf(&a, &zero_gf()), zero_gf());
    }

    #[test]
    fn test_mult_reduction() {
        // x^238 * x = x^239 = x^15 + x^2 + x + 1
        assert_eq!(
            mult_gf(&x_power(M - 1), &x_power(1)),
            bits_to_gf("1000000000000111").unwrap()
        );
        // x^238 * x^238 = x^476 = x^237 * x^239 = x^252 + x^239 + x^238 + x^237, then x^252 and x^239
        // are reduced again: x^476 = x^238 + x^237 + x^28 + x^14 + x^13 + x^2 + x + 1
        let mut expected = zero_gf();
        for i in [238, 237, 28, 14, 13, 2, 1, 0] {
            set_bit(&mut expected.limbs, i);
        }
        assert_eq!(mult_gf(&x_power(M - 1), &x_power(M - 1)), expected);
    }

    #[test]
    fn test_distributivity() {
        let mut rng = rand::rng();
        for _ in 0..10 {
            let a = random_gf(&mut rng);
            let b = random_gf(&mut rng);
            let c = random_gf(&mut rng);

            assert_eq!(
                mult_gf(&add_gf(&a, &b), &c),
                add_gf(&mult_gf(&b, &c), &mult_gf(&c, &a))
            );
        }
    }

    #[test]
    fn test_square() {
        let a = bits_to_gf(A).unwrap();

        assert_eq!(square_gf(&a), bits_to_gf(A_SQUARED).unwrap());
        assert_eq!(square_gf(&a), mult_gf(&a, &a));
    }

    #[test]
    fn test_exponentiation() {
        let a = bits_to_gf(A).unwrap();

        assert_eq!(
            horner_exponentiation_gf(&a, &N),
            bits_to_gf(A_POW_N).unwrap()
        );
        assert_eq!(horner_exponentiation_gf(&a, &[0; LIMBS]), one_gf());
    }

    #[test]
    fn test_group_order() {
        let mut rng = rand::rng();
        for _ in 0..3 {
            let d = random_nonzero_gf(&mut rng);

            assert_eq!(horner_exponentiation_gf(&d, &group_order()), one_gf());
        }
    }

    #[test]
    fn test_inverse() {
        let a = bits_to_gf(A).unwrap();
        let expected = bits_to_gf(A_INVERSE).unwrap();

        assert_eq!(inverse_fermat_gf(&a), Some(expected));
        assert_eq!(mult_gf(&a, &expected), one_gf());
        assert_eq!(inverse_fermat_gf(&zero_gf()), None);
    }

    #[test]
    fn test_trace() {
        assert_eq!(trace_gf(&zero_gf()), 0);
        assert_eq!(trace_gf(&one_gf()), 1);
        assert_eq!(trace_gf(&bits_to_gf(A).unwrap()), 0);

        // only Tr(1) and Tr(x^237) are nonzero for this generator
        let mut expected_mask = zero_gf();
        set_bit(&mut expected_mask.limbs, 0);
        set_bit(&mut expected_mask.limbs, 237);
        let mask = trace_mask_gf();
        assert_eq!(mask, expected_mask);

        let a = random_gf(&mut rand::rng());
        assert_eq!(trace_with_mask_gf(&a, &mask), trace_gf(&a));
    }
}
