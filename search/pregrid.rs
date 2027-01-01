//! Extra certificates for the four predecessor classes modulo 8.
//! For d odd the inverse of d mod 8 is d. A numerator c with c odd
//! offers weight 8 to class cd and weight 4 to the class cd+4.
//! Each class must certify the entire interval.
use std::io::Write;

#[derive(Clone, Copy, Debug)]
pub(super) struct Fork {
    pub(super) dist: u128,
    choices: [u64; 4],
}

#[inline]
fn center(a: u128, d: u64, r: i128) -> u64 {
    let t = (a >> 64) * d as u128 + ((a as u64 as u128 * d as u128) >> 64);
    (t >> 64) as u64 + (r < 0) as u64
}

pub(super) fn seek(a: u128, e: u64, best: u128) -> Option<Fork> {
    if best.leading_zeros() < 8 {
        return None;
    }
    let mut dist = [best; 4];
    let mut choices = [0u64; 4];
    let (mut g, mut d) = (0u64, 1u64);
    let mut rr = a;
    let mut ll = 0u128;
    let mut stop = 1u64 << ((best.leading_zeros() / 2).min(62));
    let bound = (u128::MAX / e as u128) * 8;
    while d <= stop {
        if d > 1 && d & 1 == 1 && rr.checked_mul(d as u128).is_some_and(|z| z <= bound) {
            let r = a.wrapping_mul(d as u128) as i128;
            let c = center(a, d, r);
            if c & 1 == 1 {
                let radius = u128::MAX / (e as u128 * d as u128);
                let i = (((c & 7) * (d & 7) & 7) >> 1) as usize;
                for (slot, weight) in [(i, 8), (i ^ 2, 4)] {
                    let threshold = radius * weight;
                    if r.unsigned_abs() > threshold {
                        break;
                    }
                    let room = if r < 0 {
                        threshold - r.unsigned_abs()
                    } else {
                        threshold + r as u128
                    };
                    let len = room / d as u128;
                    if len > dist[slot] {
                        dist[slot] = len;
                        choices[slot] = d;
                    }
                }
                let current = *dist.iter().min().unwrap();
                stop = 1u64 << ((current.leading_zeros() / 2).min(62));
            }
        }
        if rr <= 1 {
            break;
        }
        let (q, rem) = if g == 0 {
            let q = u128::MAX / rr;
            let r = u128::MAX % rr + 1;
            if r == rr {
                (q + 1, 0)
            } else {
                (q, r)
            }
        } else {
            (ll / rr, ll % rr)
        };
        if q > stop as u128 {
            break;
        }
        let nd = q * d as u128 + g as u128;
        if nd > stop as u128 {
            break;
        }
        (g, d) = (d, nd as u64);
        (ll, rr) = (rr, rem);
    }
    let len = (*dist.iter().min().unwrap()).min(a);
    (len > best).then_some(Fork { dist: len, choices })
}

impl Fork {
    pub(super) fn verify(&self, h: u128, e: u64) {
        let l = h - self.dist;
        assert!(l < h && h <= 1u128 << 127);
        for (i, &d) in self.choices.iter().enumerate() {
            assert!(d >= 3 && d % 2 == 1);
            let low = l.wrapping_mul(d as u128) as i128;
            let high = h.wrapping_mul(d as u128) as i128;
            assert!(low <= high);
            assert_eq!(high.abs_diff(low), (h - l).checked_mul(d as u128).unwrap());
            let c = center(h, d, high);
            let r = 2 * i + 1;
            let delta = ((d & 7) * (r as u64)) ^ (c & 7);
            let weight = 1u128 << delta.trailing_zeros().min(3);
            let bound = (u128::MAX / (e as u128 * d as u128)) * weight;
            assert!(weight >= 4 && low.unsigned_abs() <= bound && high.unsigned_abs() <= bound);
        }
    }

    // After byte 255 the unsigned LEB128 field stores the common bit
    // width in bits 0..5, followed by d_1,d_3,d_5,d_7 (low to high).
    pub(super) fn write(&self, out: &mut dyn Write) {
        let max = *self.choices.iter().max().unwrap();
        let width = 64 - max.leading_zeros();
        assert!((1..=63).contains(&width));
        let mut buf = [0u8; 40];
        let mut used = 0;
        let mut v = width as u128;
        let mut bits = 6;
        for &d in &self.choices {
            v |= (d as u128) << bits;
            bits += width;
            while bits >= 7 {
                buf[used] = 128 | v as u8;
                used += 1;
                bits -= 7;
                v >>= 7;
            }
        }
        if bits > 0 {
            buf[used] = 128 | v as u8;
            used += 1;
        }
        while buf[used - 1] == 128 {
            used -= 1;
        }
        buf[used - 1] &= 127;
        out.write_all(&[255]).unwrap();
        out.write_all(&buf[..used]).unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn tiny_encoding() {
        let mut buf = Vec::new();
        Fork {
            dist: 1,
            choices: [3, 5, 7, 3],
        }
        .write(&mut buf);
        assert_eq!(buf[0], 255);
        let n = buf[1..]
            .iter()
            .rev()
            .fold(0u128, |v, &b| 128 * v + (b & 127) as u128);
        assert_eq!(n, 3 + (3 << 6) + (5 << 9) + (7 << 12) + (3 << 15));
    }
}
