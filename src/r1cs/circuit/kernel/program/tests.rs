use super::*;
use crate::r1cs::circuit::Form;
use crate::test_rng::prng_u64;

#[test]
fn call_arguments_group_forms_only_between_span_boundaries() {
    let mut bytes = 8u32.to_le_bytes().to_vec();
    for (tag, fields) in [
        (5, &[2u32, 1, 7][..]),
        (5, &[0]),
        (0, &[70]),
        (1, &[3]),
        (2, &[11, 6]),
        (3, &[0, 16, 8]),
        (4, &[1, 2, 3]),
        (5, &[1, 0]),
    ] {
        bytes.push(tag);
        bytes.extend(fields.iter().flat_map(|n| n.to_le_bytes()));
    }
    let mut widths = [0];
    let mut r = Reader::new(&bytes);
    let spans = r.arg_spans(&mut widths).unwrap();
    assert!(r.at_end().unwrap());
    assert_eq!(widths, [24]);
    let [
        ArgSpan::Bus(head),
        ArgSpan::Fill {
            one: false,
            len: 70,
        },
        ArgSpan::Fill { one: true, len: 3 },
        ArgSpan::Pins {
            start_pin: 11,
            len: 6,
        },
        ArgSpan::Priv {
            slot: 0,
            start_bit: 16,
            len: 8,
        },
        ArgSpan::ChildOut {
            call_idx: 1,
            start_bit: 2,
            len: 3,
        },
        ArgSpan::Bus(tail),
    ] = spans.as_slice()
    else {
        panic!("unexpected arguments {spans:?}")
    };
    assert_eq!(head.len(), 2);
    assert_eq!(&*head.form(0), &[1, 7]);
    assert!(head.form(1).is_empty());
    assert_eq!(tail.len(), 1);
    assert_eq!(&*tail.form(0), &[0]);
    assert!(Reader::new(&bytes).arg_spans(&mut []).is_err());
    assert!(
        Reader::new(&bytes[..bytes.len() - 1])
            .arg_spans(&mut widths)
            .is_err()
    );
}

#[test]
fn mux_decode_keeps_carry_order_and_checks_both_widths() {
    let mut bytes = Vec::new();
    for out in [12, 13, 19] {
        bytes.push(2);
        // A selector larger than the inline capacity, then two one-bit buses.
        bytes.extend(
            [out, 5u32, 1, 2, 3, 4, 5, 1, 1, 6, 1, 1, 7]
                .into_iter()
                .flat_map(u32::to_le_bytes),
        );
    }
    let read = |bytes: &[u8]| Reader::new(bytes).steps(3);
    let steps = read(&bytes).unwrap();
    assert!(matches!(&steps[..],
        [Step::MuxBits {out_pin:12,bits:a}, Step::MuxBits {out_pin:19,bits:b}]
            if a.count == 2 && b.count == 1));
    let end = bytes.len();
    bytes[end - 12..end - 8].copy_from_slice(&0u32.to_le_bytes());
    assert!(read(&bytes).is_err());
}

#[test]
fn product_groups_end_before_a_read_or_another_instruction() {
    let mut bytes = Vec::new();
    let mut push = |out: u32, input: u32| {
        bytes.push(1);
        bytes.extend([out, 1, input, 1, 1].into_iter().flat_map(u32::to_le_bytes));
    };
    // Cross a word boundary, then read the first result in the next group.
    for i in 0..65 {
        push(100 + i, 2 + i);
    }
    push(165, 100);
    bytes.push(3); // An affine step between product groups.
    bytes.extend([166u32, 1, 1, 165].into_iter().flat_map(u32::to_le_bytes));
    bytes.push(1);
    bytes.extend(
        [167u32, 1, 166, 1, 2]
            .into_iter()
            .flat_map(u32::to_le_bytes),
    );
    let products = Reader::new(&bytes).steps(68).unwrap();
    assert!(matches!(&products[..], [
        Step::Products {out_pin:100,a,b},
        Step::Products {out_pin:165,a:next,..},
        Step::Affine {out_pin:166,..},
        Step::Products {out_pin:167,a:last,..}
    ] if a.len()==65 && b.len()==65 && *next.form(0)==[100] && *last.form(0)==[166]));
}

/// Joining products must not change what a frame computes. The programs here mix long
/// independent runs with products that read the one before, their own output or a later
/// pin, and with gaps in the output pins.
#[test]
fn joined_products_compute_what_the_single_products_did() {
    let mut state = 0x5EED_0FA7_E57A_11CEu64;
    let mut next = |n: usize| (prng_u64(&mut state) >> 11) as usize % n;
    // Runs the program on `frame`, pin by pin: bit `p` is pin `p`, and pin zero is one.
    let run = |steps: &[Step], frame: &mut Vec<bool>, together: bool| {
        let form =
            |frame: &[bool], form: &[u32]| form.iter().fold(false, |x, &p| x ^ frame[p as usize]);
        for step in steps {
            match step {
                Step::Products { out_pin, a, b } if together => {
                    // All of a batch at once, as the witness writer reads them by words.
                    let values: Vec<bool> = (0..a.len())
                        .map(|i| form(frame, &a.form(i)) & form(frame, &b.form(i)))
                        .collect();
                    let out = *out_pin as usize;
                    frame[out..out + values.len()].copy_from_slice(&values);
                }
                Step::Products { out_pin, a, b } => {
                    for i in 0..a.len() {
                        frame[*out_pin as usize + i] =
                            form(frame, &a.form(i)) & form(frame, &b.form(i));
                    }
                }
                _ => unreachable!(),
            }
        }
    };
    let mut joined_steps = 0;
    for _ in 0..300 {
        let inputs = 40;
        let mut steps = Vec::new();
        let mut out = inputs as u32 + 1;
        for _ in 0..60 + next(200) {
            if next(12) == 0 {
                out += 1 + next(3) as u32; // a gap, as another step's outputs leave
            }
            let mut operand = |own: u32| -> Form {
                (0..next(4))
                    .map(|_| match next(40) {
                        0 => own,                                                // its own output
                        1 => own + 1 + next(5) as u32, // a pin not yet written
                        2..=5 => own - 1 - next(3.min(own as usize - 1)) as u32, // a recent one
                        _ => next(inputs + 1) as u32,  // an input, or the unit
                    })
                    .collect()
            };
            let (a, b) = (operand(out), operand(out));
            steps.push((out, a, b));
            out += 1;
        }
        let pins = out as usize + 8;
        let mut bytes = Vec::new();
        for (out, a, b) in &steps {
            bytes.push(1);
            bytes.extend(out.to_le_bytes());
            for pins in [a, b] {
                bytes.extend((pins.len() as u32).to_le_bytes());
                bytes.extend(pins.iter().flat_map(|x| x.to_le_bytes()));
            }
        }
        let mut reader = Reader::new(&bytes);
        let joined = reader.steps(steps.len()).unwrap();
        assert!(reader.at_end().unwrap());
        joined_steps += joined
            .iter()
            .filter(|step| matches!(step,Step::Products{a,..} if a.len()>=4))
            .count();
        let outputs = |steps: &[Step]| -> usize {
            steps
                .iter()
                .map(|step| match step {
                    Step::Products { a, .. } => a.len(),
                    _ => 1,
                })
                .sum()
        };
        assert_eq!(outputs(&joined), steps.len());
        for _ in 0..4 {
            let mut frame: Vec<bool> = (0..pins).map(|_| next(2) == 1).collect();
            frame[0] = true;
            let (mut single, mut in_order, mut together) = (frame.clone(), frame.clone(), frame);
            for (pin, a, b) in &steps {
                let read = |pins: &[u32]| pins.iter().fold(false, |x, &p| x ^ single[p as usize]);
                single[*pin as usize] = read(a) & read(b);
            }
            run(&joined, &mut in_order, false);
            run(&joined, &mut together, true);
            assert_eq!(single, in_order);
            assert_eq!(single, together);
        }
    }
    assert!(joined_steps > 300, "only {joined_steps} batches");
}
