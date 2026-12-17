//! Immutable witness operands. Store a consecutive pin span in two integers,
//! constant bits as bits, and arbitrary XOR forms as flat pins with offsets.
//!
//! A bus is also read 64 bits at a time ([`Bus::word`]). Compile the runs of pins
//! for each word on first use. Bit-sliced frames only need the original forms.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Bus {
    Span {
        first: u32,
        len: u32,
    },
    Constants {
        bits: Box<[u64]>,
        len: usize,
    },
    Forms {
        ends: Box<[u32]>,
        pins: Box<[u32]>,
        #[serde(skip)]
        words: std::sync::OnceLock<Box<Words>>,
    },
}

/// One source of a 64-bit word of a bus. A word is the XOR of its parts.
#[derive(Clone, Copy, Debug)]
enum Part {
    /// `bits` consecutive pins from `pin`, at bits `shift..`.
    Run { pin: u32, shift: u8, bits: u8 },
    /// Every second pin from `pin`, `bits` of them, at bits `shift..`. A level of a
    /// balanced product tree reads the level below this way.
    Alternate { pin: u32, shift: u8, bits: u8 },
    /// `bits` consecutive pins from `pin`, each at two adjacent bits from `shift`. A level
    /// of a one-hot decoder reads the level above this way.
    Doubled { pin: u32, shift: u8, bits: u8 },
    /// One pin at every bit of `mask`. Pin zero is the unit.
    Fan { pin: u32, mask: u64 },
}

/// The words of a bus of XOR forms, each as its parts.
#[derive(Clone, Debug)]
pub struct Words {
    /// For each word, where its parts end in `parts`.
    ends: Box<[u32]>,
    parts: Box<[Part]>,
    /// The least and greatest pins read, the unit aside. `None` if there are none.
    pins: Option<(u32, u32)>,
}

/// The `bits` bits (`1..=64`) from pin `pin` of the frame whose words start at `base`.
/// Pin zero reads as zero.
#[inline]
pub(super) fn read_chunk(w: &[u64], base: usize, pin: u32, bits: u32) -> u64 {
    if pin == 0 {
        return 0;
    }
    let bit = (pin - 1) as usize;
    let word = base + bit / 64;
    let offset = bit % 64;
    let mut v = w[word] >> offset;
    if offset + bits as usize > 64 {
        v |= w[word + 1] << (64 - offset);
    }
    v & (u64::MAX >> (64 - bits))
}

/// Bits `0, 2, 4, ..` of `x`, as the low half of a word.
#[inline]
fn even_bits(mut x: u64) -> u64 {
    x &= 0x5555_5555_5555_5555;
    x = (x | (x >> 1)) & 0x3333_3333_3333_3333;
    x = (x | (x >> 2)) & 0x0F0F_0F0F_0F0F_0F0F;
    x = (x | (x >> 4)) & 0x00FF_00FF_00FF_00FF;
    x = (x | (x >> 8)) & 0x0000_FFFF_0000_FFFF;
    (x | (x >> 16)) & 0x0000_0000_FFFF_FFFF
}

/// Each of the low 32 bits of `x`, twice: bit `i` at bits `2 * i` and `2 * i + 1`.
#[inline]
fn doubled_bits(mut x: u64) -> u64 {
    x = (x | (x << 16)) & 0x0000_FFFF_0000_FFFF;
    x = (x | (x << 8)) & 0x00FF_00FF_00FF_00FF;
    x = (x | (x << 4)) & 0x0F0F_0F0F_0F0F_0F0F;
    x = (x | (x << 2)) & 0x3333_3333_3333_3333;
    x = (x | (x << 1)) & 0x5555_5555_5555_5555;
    x | (x << 1)
}

/// A run of consecutive pins at consecutive bits of a word, while it may still grow: the
/// pin and the bit it starts at. Pin zero stands for a place of a form that reads the unit.
#[derive(Clone, Copy)]
struct Growing {
    pin: u32,
    shift: u8,
}

impl Words {
    /// The fewest bits of a run that is a part as it stands. A shorter one is looked at
    /// again with the rest of the word, which may read its pins a better way.
    const LONG: u8 = 8;

    fn new(ends: &[u32], pins: &[u32]) -> Self {
        let len = ends.len();
        let mut word_ends = Vec::with_capacity(len.div_ceil(64));
        let mut parts = Vec::new();
        // The pins one word reads outside its long runs, each with the bits that read it.
        let mut taps: Vec<(u32, u64)> = Vec::new();
        // The runs through the form before, one for each of its places.
        let (mut runs, mut next) = (Vec::<Growing>::new(), Vec::<Growing>::new());
        // Whether a pin goes on from the pin at the same place of the form before.
        let grows = |(&pin, &last): (&u32, &u32)| match last {
            0 => pin == 0,
            _ => pin.checked_sub(1) == Some(last),
        };
        let mut start = 0;
        for word in 0..len.div_ceil(64) {
            taps.clear();
            let mut unit = 0;
            // Ends a run before bit `end` of the word.
            let mut close = |run: Growing, end: u8| {
                let Growing { pin, shift } = run;
                let bits = end - shift;
                if pin == 0 {
                    // The unit, gathered below.
                } else if bits >= Self::LONG {
                    parts.push(Part::Run { pin, shift, bits });
                } else {
                    taps.extend((shift..end).map(|bit| (pin + u32::from(bit - shift), 1 << bit)));
                }
            };
            let mut last: &[u32] = &[];
            let bits = 64 * word..len.min(64 * word + 64);
            for bit in bits.clone() {
                let end = ends[bit] as usize;
                let form = &pins[start..end];
                let shift = (bit % 64) as u8;
                let units = form.iter().filter(|&&pin| pin == 0).count();
                unit ^= (units as u64 & 1) << shift;
                // Mostly a form is the form before, one pin on at every place.
                if form.len() != last.len() || !form.iter().zip(last).all(grows) {
                    for (place, &pin) in form.iter().enumerate() {
                        match (runs.get(place), last.get(place)) {
                            (Some(&run), Some(last)) if grows((&pin, last)) => next.push(run),
                            (run, _) => {
                                if let Some(&run) = run {
                                    close(run, shift);
                                }
                                next.push(Growing { pin, shift });
                            }
                        }
                    }
                    for &run in runs.iter().skip(form.len()) {
                        close(run, shift);
                    }
                    std::mem::swap(&mut runs, &mut next);
                    next.clear();
                }
                last = form;
                start = end;
            }
            for run in runs.drain(..) {
                close(run, bits.len() as u8);
            }
            if unit != 0 {
                parts.push(Part::Fan { pin: 0, mask: unit });
            }
            taps.sort_unstable_by_key(|tap| tap.0);
            // A pin that a form names twice cancels there.
            taps.dedup_by(|next, kept| {
                let same = next.0 == kept.0;
                if same {
                    kept.1 ^= next.1;
                }
                same
            });
            Self::word_parts(&mut taps, &mut parts);
            word_ends.push(u32::try_from(parts.len()).expect("bus exceeds 32-bit part offsets"));
        }
        // Less one, the unit is the greatest pin there is: it is never the least if any other is read.
        let least = pins.iter().map(|pin| pin.wrapping_sub(1)).min();
        let least = least.and_then(|pin| pin.checked_add(1));
        Self {
            ends: word_ends.into_boxed_slice(),
            parts: parts.into_boxed_slice(),
            pins: least.zip(pins.iter().copied().max()),
        }
    }

    /// Appends the parts of one word, whose pins and their bits are `taps` in pin order.
    /// Any split into parts gives the same word; this one looks for the long runs.
    fn word_parts(taps: &mut [(u32, u64)], parts: &mut Vec<Part>) {
        for at in 0..taps.len() {
            let (pin, mask) = taps[at];
            if mask == 0 {
                continue; // cancelled, or taken by an earlier run
            }
            let shift = mask.trailing_zeros();
            // Takes the taps of the pins `stride` apart after `pin` while each reads `bits`,
            // `step` further up the word than the one before. Returns how many pins that is,
            // `pin` included.
            let mut run = |stride: u32, bits: u64, step: u32| -> u32 {
                let width = 64 - bits.leading_zeros();
                let mut count = 1;
                let mut next = at;
                loop {
                    let to = shift + step * count;
                    let Some(wanted) = pin.checked_add(stride * count) else {
                        break;
                    };
                    if to + width > 64 {
                        break;
                    }
                    while next < taps.len() && taps[next].0 < wanted {
                        next += 1;
                    }
                    if next == taps.len() || taps[next] != (wanted, bits << to) {
                        break;
                    }
                    taps[next].1 = 0;
                    count += 1;
                }
                count
            };
            if mask.count_ones() == 1 {
                let bits = run(1, 1, 1);
                if bits > 1 {
                    parts.push(Part::Run {
                        pin,
                        shift: shift as u8,
                        bits: bits as u8,
                    });
                    continue;
                }
                // Reading `bits` alternate pins takes `2 * bits - 1` consecutive ones.
                let bits = run(2, 1, 1);
                for from in (0..bits).step_by(32) {
                    let part = (bits - from).min(32) as u8;
                    parts.push(if part == 1 {
                        Part::Run {
                            pin: pin + 2 * from,
                            shift: (shift + from) as u8,
                            bits: 1,
                        }
                    } else {
                        Part::Alternate {
                            pin: pin + 2 * from,
                            shift: (shift + from) as u8,
                            bits: part,
                        }
                    });
                }
                continue;
            }
            if mask >> shift == 3 {
                let bits = run(1, 3, 2);
                if bits > 1 {
                    parts.push(Part::Doubled {
                        pin,
                        shift: shift as u8,
                        bits: bits as u8,
                    });
                    continue;
                }
            }
            parts.push(Part::Fan { pin, mask });
        }
    }

    #[inline]
    fn word(&self, word: usize, w: &[u64], base: usize, unit: u64) -> u64 {
        let start = if word == 0 { 0 } else { self.ends[word - 1] };
        let mut value = 0;
        for part in &self.parts[start as usize..self.ends[word] as usize] {
            value ^= match *part {
                Part::Run { pin, shift, bits } => read_chunk(w, base, pin, bits.into()) << shift,
                Part::Alternate { pin, shift, bits } => {
                    even_bits(read_chunk(w, base, pin, 2 * u32::from(bits) - 1)) << shift
                }
                Part::Doubled { pin, shift, bits } => {
                    doubled_bits(read_chunk(w, base, pin, bits.into())) << shift
                }
                Part::Fan { pin, mask } => {
                    let bit = if pin == 0 {
                        unit & 1
                    } else {
                        read_chunk(w, base, pin, 1)
                    };
                    mask & 0u64.wrapping_sub(bit)
                }
            };
        }
        value
    }
}

pub enum Pins<'a> {
    One(u32),
    Many(&'a [u32]),
}

impl std::ops::Deref for Pins<'_> {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        match self {
            Self::One(pin) => std::slice::from_ref(pin),
            Self::Many(pins) => pins,
        }
    }
}

impl Bus {
    pub fn len(&self) -> usize {
        match self {
            Self::Span { len, .. } => *len as usize,
            Self::Constants { len, .. } => *len,
            Self::Forms { ends, .. } => ends.len(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub fn form(&self, i: usize) -> Pins<'_> {
        assert!(i < self.len());
        match self {
            Self::Span { first, .. } => Pins::One(*first + i as u32),
            Self::Constants { bits, .. } => {
                if (bits[i / 64] >> (i % 64)) & 1 == 1 {
                    Pins::One(0)
                } else {
                    Pins::Many(&[])
                }
            }
            Self::Forms { ends, pins, .. } => {
                let lo = if i == 0 { 0 } else { ends[i - 1] };
                Pins::Many(&pins[lo as usize..ends[i] as usize])
            }
        }
    }
    /// Bits `64 * word..` of the bus, up to 64 of them and zero past its end, in the frame
    /// whose words start at `base`. `unit` is the value of pin zero. It is the same value
    /// as the forms give bit by bit.
    #[inline]
    pub(super) fn word(&self, word: usize, w: &[u64], base: usize, unit: u64) -> u64 {
        match self {
            Self::Span { first, len } => {
                let at = 64 * word as u32;
                let bits = (*len - at).min(64);
                match *first + at {
                    // A span from pin zero is the unit and then the pins from one.
                    0 if bits == 1 => unit & 1,
                    0 => (unit & 1) | (read_chunk(w, base, 1, bits - 1) << 1),
                    pin => read_chunk(w, base, pin, bits),
                }
            }
            Self::Constants { bits, .. } => bits[word] & 0u64.wrapping_sub(unit & 1),
            Self::Forms { words, ends, pins } => words
                .get_or_init(|| Box::new(Words::new(ends, pins)))
                .word(word, w, base, unit),
        }
    }
    /// The least and greatest pins the bus reads, the unit aside.
    pub(super) fn pins(&self) -> Option<(u32, u32)> {
        match self {
            Self::Span { first, len } => {
                let last = (*first + *len).checked_sub(1).filter(|&last| last != 0)?;
                Some(((*first).max(1), last))
            }
            Self::Constants { .. } => None,
            Self::Forms { words, ends, pins } => {
                words.get_or_init(|| Box::new(Words::new(ends, pins))).pins
            }
        }
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Pins<'_>> {
        (0..self.len()).map(|i| self.form(i))
    }
    pub(super) fn contiguous(&self) -> Option<u32> {
        match *self {
            Self::Span { first, len } if first != 0 && len != 0 => Some(first),
            _ => None,
        }
    }
    /// The first pin and the length of the longest prefix that is consecutive pins.
    pub(super) fn leading_pins(&self) -> (u32, usize) {
        match self {
            Self::Span { first, len } if *first != 0 => (*first, *len as usize),
            Self::Forms { .. } => {
                let first = match *self.form(0) {
                    [pin] if pin != 0 => pin,
                    _ => return (0, 0),
                };
                let consecutive = |&i: &usize| *self.form(i) == [first + i as u32];
                (first, (0..self.len()).take_while(consecutive).count())
            }
            _ => (0, 0),
        }
    }
    pub(super) fn from_parts(ends: Vec<u32>, pins: Vec<u32>) -> Self {
        let len = ends.len();
        if len == 0 {
            return Self::Span { first: 0, len: 0 };
        }
        if pins.len() == len
            && ends.iter().enumerate().all(|(i, &e)| e as usize == i + 1)
            && pins
                .iter()
                .enumerate()
                .all(|(i, &p)| p.checked_sub(pins[0]) == Some(i as u32))
        {
            return Self::Span {
                first: pins[0],
                len: len as u32,
            };
        }
        if pins.iter().all(|&p| p == 0)
            && ends
                .iter()
                .scan(0, |prev, &e| {
                    let delta = e - *prev;
                    *prev = e;
                    Some(delta)
                })
                .all(|d| d <= 1)
        {
            let mut bits = vec![0; len.div_ceil(64)];
            let mut prev = 0;
            for (i, end) in ends.into_iter().enumerate() {
                if end != prev {
                    bits[i / 64] |= 1 << (i % 64);
                }
                prev = end;
            }
            return Self::Constants {
                bits: bits.into_boxed_slice(),
                len,
            };
        }
        Self::Forms {
            words: Default::default(),
            ends: ends.into_boxed_slice(),
            pins: pins.into_boxed_slice(),
        }
    }
}

impl From<Vec<Vec<u32>>> for Bus {
    fn from(forms: Vec<Vec<u32>>) -> Self {
        let mut ends = Vec::with_capacity(forms.len());
        let mut pins = Vec::new();
        for f in forms {
            pins.extend(f);
            ends.push(u32::try_from(pins.len()).expect("bus exceeds 32-bit pin offsets"));
        }
        Self::from_parts(ends, pins)
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;

    /// A deterministic stream of test values.
    pub struct Stream(pub u64);
    impl Stream {
        pub fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15)
        }
        pub fn below(&mut self, n: usize) -> usize {
            (self.next() >> 11) as usize % n
        }
    }

    /// A bus of `len` forms over pins `0..=pins`, in the shapes circuits use and a few they
    /// do not: stretches of several consecutive runs, of alternate pins, of pins that each
    /// feed two bits, of one pin under a constant pattern, of constants, and of unrelated pins.
    pub fn bus(stream: &mut Stream, len: usize, pins: u32) -> Bus {
        let mut forms: Vec<Vec<u32>> = Vec::with_capacity(len);
        let pin = |from: usize, step: usize, i: usize| -> Option<u32> {
            u32::try_from(from + step * i).ok().filter(|&p| p <= pins)
        };
        while forms.len() < len {
            let stretch = (1 + stream.below(150)).min(len - forms.len());
            let shape = stream.below(8);
            let layers: Vec<usize> = (0..1 + stream.below(4))
                .map(|_| stream.below(pins as usize + 1))
                .collect();
            let pattern = stream.next();
            let inverted = stream.below(3) == 0;
            for i in 0..stretch {
                let set = (pattern >> (i % 64)) & 1 == 1;
                let mut form: Vec<u32> = match shape {
                    0 => layers.iter().filter_map(|&from| pin(from, 1, i)).collect(),
                    1 => layers.iter().filter_map(|&from| pin(from, 2, i)).collect(),
                    2 => layers
                        .iter()
                        .filter_map(|&from| pin(from, 1, i / 2))
                        .collect(),
                    3 if set => layers.iter().map(|&from| from as u32).collect(),
                    4 if set => vec![0],
                    5 => (0..stream.below(5))
                        .map(|_| stream.below(pins as usize + 1) as u32)
                        .collect(),
                    6 => vec![layers[0] as u32, layers[0] as u32, (i % 2) as u32],
                    // Runs that start again at different bits.
                    7 => (layers.iter().zip(0..))
                        .filter_map(|(&from, k)| pin(from, 1, i % (8 << k)))
                        .collect(),
                    _ => Vec::new(),
                };
                if inverted && shape != 4 {
                    form.insert(0, 0);
                }
                forms.push(form);
            }
        }
        forms.into()
    }

    /// Bit `i` of `bus` in the frame `w`, from its form.
    pub fn bit(bus: &Bus, i: usize, w: &[u64], unit: u64) -> u64 {
        bus.form(i).iter().fold(0, |acc, &pin| {
            acc ^ match pin {
                0 => unit,
                _ => (w[(pin as usize - 1) / 64] >> ((pin - 1) % 64)) & 1,
            }
        })
    }

    #[test]
    fn words_are_the_forms_read_64_at_a_time() {
        let mut stream = Stream(0x1234_5678_9ABC_DEF1);
        let mut kinds = [0usize; 3];
        for round in 0..4000 {
            let pins: u32 = [70, 200, 1000][round % 3];
            let frame: Vec<u64> = (0..pins.div_ceil(64) + 1).map(|_| stream.next()).collect();
            let len = 1 + stream.below(300);
            let bus = match round % 5 {
                // The plain shapes, which become spans and constants.
                0 => Bus::from(
                    (0..len.min(pins as usize - 1))
                        .map(|i| vec![(round as u32 / 5) % 2 + i as u32])
                        .collect::<Vec<_>>(),
                ),
                1 => Bus::from(
                    (0..len)
                        .map(|_| vec![0; stream.below(2)])
                        .collect::<Vec<_>>(),
                ),
                _ => bus(&mut stream, len, pins),
            };
            kinds[match bus {
                Bus::Span { .. } => 0,
                Bus::Constants { .. } => 1,
                Bus::Forms { .. } => 2,
            }] += 1;
            let read = || (0..bus.len()).flat_map(|i| bus.form(i).to_vec());
            let read = || read().filter(|&pin| pin != 0);
            assert_eq!(bus.pins(), read().min().zip(read().max()));
            for unit in [0, 1] {
                for word in 0..bus.len().div_ceil(64) {
                    let expected = (64 * word..bus.len().min(64 * word + 64))
                        .fold(0, |acc, i| acc | (bit(&bus, i, &frame, unit) << (i % 64)));
                    assert_eq!(
                        bus.word(word, &frame, 0, unit),
                        expected,
                        "word {word} of {bus:?}"
                    );
                }
            }
        }
        assert!(kinds.iter().all(|&count| count > 100), "{kinds:?}");
    }

    #[test]
    fn words_find_the_long_runs() {
        let parts = |forms: Vec<Vec<u32>>| match Bus::from(forms) {
            Bus::Forms { ends, pins, .. } => Words::new(&ends, &pins).parts.len(),
            _ => panic!("expected forms"),
        };
        // 128 bits of three consecutive runs and the unit: four parts a word.
        assert_eq!(
            parts((0..128).map(|i| vec![0, 5 + i, 300 + i, 700 + i]).collect()),
            8
        );
        // A run beside two shorter ones over the same pins: a part each, though the word
        // reads each of those pins twice.
        assert_eq!(
            parts((0..64).map(|i| vec![5 + i, 300 + i % 32]).collect()),
            3
        );
        // A level of a product tree over inverted bits: alternate pins, 32 a part.
        assert_eq!(parts((0..64).map(|i| vec![0, 1 + 2 * i]).collect()), 3);
        // A level of a decoder: each pin of the level above, twice.
        assert_eq!(parts((0..64).map(|i| vec![9 + i / 2]).collect()), 1);
        // A correction: one pin wherever a constant has a bit.
        assert_eq!(
            parts((0..64).map(|i| vec![77; (i % 3 == 0) as usize]).collect()),
            1
        );
    }
}
