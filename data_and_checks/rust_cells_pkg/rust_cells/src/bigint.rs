//! Exact arbitrary-precision unsigned/signed integers and rationals (`std`-only).
//! Used in Stages D, G, and J of `ENGINE_SPEC.md` so large lane designs and `--base`
//! expansions never overflow or use floating point.
#![allow(dead_code)]

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Rem, Sub};

/// Exact Python-style floor division (toward -infinity) for `i128`, supporting negative divisors.
#[inline]
pub fn div_floor_i128(a: i128, b: i128) -> i128 {
    debug_assert!(b != 0);
    let q = a / b;
    let r = a % b;
    if r != 0 && ((r < 0) != (b < 0)) {
        q - 1
    } else {
        q
    }
}

/// Exact Python-style `divmod(a, b)` for `i128` (`r` has the sign of `b`).
#[inline]
pub fn div_mod_floor_i128(a: i128, b: i128) -> (i128, i128) {
    let q = div_floor_i128(a, b);
    (q, a - q * b)
}

#[inline]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

#[inline]
pub fn gcd_i64(a: i64, b: i64) -> i64 {
    gcd_u64(a.unsigned_abs(), b.unsigned_abs()) as i64
}

#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

#[inline]
pub fn gcd_i128(a: i128, b: i128) -> i128 {
    gcd_u128(a.unsigned_abs(), b.unsigned_abs()) as i128
}

/// Extended GCD for `i128`: returns `(g, x, y)` with `g >= 0` and `a*x + b*y == g`.
pub fn egcd_i128(a: i128, b: i128) -> (i128, i128, i128) {
    let (mut old_r, mut r) = (a, b);
    let (mut old_s, mut s) = (1i128, 0i128);
    let (mut old_t, mut t) = (0i128, 1i128);
    while r != 0 {
        let q = old_r / r;
        let nr = old_r - q * r;
        old_r = r;
        r = nr;
        let ns = old_s - q * s;
        old_s = s;
        s = ns;
        let nt = old_t - q * t;
        old_t = t;
        t = nt;
    }
    if old_r < 0 {
        (-old_r, -old_s, -old_t)
    } else {
        (old_r, old_s, old_t)
    }
}

/// Arbitrary-precision non-negative integer, little-endian base 2^32 limbs.
#[derive(Clone, Eq, PartialEq, Hash, Default)]
pub struct BigUint {
    pub(crate) limbs: Vec<u32>,
}

impl BigUint {
    #[inline]
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    #[inline]
    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    #[inline]
    pub fn is_one(&self) -> bool {
        self.limbs.len() == 1 && self.limbs[0] == 1
    }

    #[inline]
    pub fn is_even(&self) -> bool {
        self.limbs.is_empty() || (self.limbs[0] & 1) == 0
    }

    #[inline]
    fn norm(&mut self) {
        while let Some(&0) = self.limbs.last() {
            self.limbs.pop();
        }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else if v <= u32::MAX as u64 {
            Self {
                limbs: vec![v as u32],
            }
        } else {
            Self {
                limbs: vec![v as u32, (v >> 32) as u32],
            }
        }
    }

    pub fn from_u128(mut v: u128) -> Self {
        let mut limbs = Vec::with_capacity(4);
        while v != 0 {
            limbs.push(v as u32);
            v >>= 32;
        }
        Self { limbs }
    }

    pub fn to_u64(&self) -> Option<u64> {
        match self.limbs.len() {
            0 => Some(0),
            1 => Some(self.limbs[0] as u64),
            2 => Some((self.limbs[0] as u64) | ((self.limbs[1] as u64) << 32)),
            _ => None,
        }
    }

    pub fn to_u128(&self) -> Option<u128> {
        if self.limbs.len() > 4 {
            return None;
        }
        let mut v = 0u128;
        for (i, &w) in self.limbs.iter().enumerate() {
            v |= (w as u128) << (32 * i);
        }
        Some(v)
    }

    pub fn bit_len(&self) -> usize {
        match self.limbs.last() {
            None => 0,
            Some(&top) => (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
        }
    }

    pub fn trailing_zeros(&self) -> usize {
        for (i, &w) in self.limbs.iter().enumerate() {
            if w != 0 {
                return i * 32 + w.trailing_zeros() as usize;
            }
        }
        0
    }

    pub fn shl_bits(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let word_shift = bits / 32;
        let bit_shift = bits % 32;
        let mut out = vec![0u32; self.limbs.len() + word_shift + 1];
        if bit_shift == 0 {
            out[word_shift..word_shift + self.limbs.len()].copy_from_slice(&self.limbs);
        } else {
            let mut carry = 0u32;
            for (i, &w) in self.limbs.iter().enumerate() {
                out[word_shift + i] = (w << bit_shift) | carry;
                carry = w >> (32 - bit_shift);
            }
            out[word_shift + self.limbs.len()] = carry;
        }
        let mut res = Self { limbs: out };
        res.norm();
        res
    }

    pub fn shr_bits(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let word_shift = bits / 32;
        if word_shift >= self.limbs.len() {
            return Self::zero();
        }
        let bit_shift = bits % 32;
        let new_len = self.limbs.len() - word_shift;
        let mut out = vec![0u32; new_len];
        if bit_shift == 0 {
            out.copy_from_slice(&self.limbs[word_shift..]);
        } else {
            let mut carry = 0u32;
            for i in (0..new_len).rev() {
                let w = self.limbs[word_shift + i];
                out[i] = (w >> bit_shift) | carry;
                carry = w << (32 - bit_shift);
            }
        }
        let mut res = Self { limbs: out };
        res.norm();
        res
    }

    pub fn add_ref(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *other.limbs.get(i).unwrap_or(&0) as u64;
            let s = a + b + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        Self { limbs: out }
    }

    /// Requires `self >= other`.
    pub fn sub_ref(&self, other: &Self) -> Self {
        debug_assert!(self >= other);
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow: u64 = 0;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as u64;
            let b = *other.limbs.get(i).unwrap_or(&0) as u64 + borrow;
            if a >= b {
                out.push((a - b) as u32);
                borrow = 0;
            } else {
                out.push(((1u64 << 32) + a - b) as u32);
                borrow = 1;
            }
        }
        debug_assert_eq!(borrow, 0);
        let mut r = Self { limbs: out };
        r.norm();
        r
    }

    pub fn mul_u32(&self, k: u32) -> Self {
        if self.is_zero() || k == 0 {
            return Self::zero();
        }
        if k == 1 {
            return self.clone();
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u64 = 0;
        let k64 = k as u64;
        for &w in &self.limbs {
            let p = (w as u64) * k64 + carry;
            out.push(p as u32);
            carry = p >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        Self { limbs: out }
    }

    pub fn mul_ref(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        if other.limbs.len() == 1 {
            return self.mul_u32(other.limbs[0]);
        }
        if self.limbs.len() == 1 {
            return other.mul_u32(self.limbs[0]);
        }
        let mut out = vec![0u32; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let a64 = a as u64;
            let mut carry: u64 = 0;
            for (j, &b) in other.limbs.iter().enumerate() {
                let prod = a64 * (b as u64) + (out[i + j] as u64) + carry;
                out[i + j] = prod as u32;
                carry = prod >> 32;
            }
            out[i + other.limbs.len()] = carry as u32;
        }
        let mut r = Self { limbs: out };
        r.norm();
        r
    }

    pub fn div_rem_u32(&self, d: u32) -> (Self, u32) {
        assert!(d != 0, "BigUint division by zero");
        if self.is_zero() {
            return (Self::zero(), 0);
        }
        let mut q = vec![0u32; self.limbs.len()];
        let mut rem: u64 = 0;
        let d64 = d as u64;
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 32) | (self.limbs[i] as u64);
            q[i] = (cur / d64) as u32;
            rem = cur % d64;
        }
        let mut qn = Self { limbs: q };
        qn.norm();
        (qn, rem as u32)
    }

    /// Exact quotient and remainder via Knuth Algorithm D (base 2^32).
    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        assert!(!rhs.is_zero(), "BigUint division by zero");
        match self.cmp(rhs) {
            Ordering::Less => return (Self::zero(), self.clone()),
            Ordering::Equal => return (Self::one(), Self::zero()),
            Ordering::Greater => {}
        }
        if rhs.limbs.len() == 1 {
            let (q, r) = self.div_rem_u32(rhs.limbs[0]);
            return (q, Self::from_u64(r as u64));
        }
        if let (Some(a), Some(b)) = (self.to_u128(), rhs.to_u128()) {
            return (Self::from_u128(a / b), Self::from_u128(a % b));
        }

        let n = rhs.limbs.len();
        let m = self.limbs.len() - n;
        let shift = rhs.limbs[n - 1].leading_zeros() as usize;
        let vn = rhs.shl_bits(shift).limbs;
        debug_assert_eq!(vn.len(), n);

        let mut un = self.shl_bits(shift).limbs;
        un.resize(m + n + 1, 0);

        let mut q = vec![0u32; m + 1];
        let v1 = vn[n - 1] as u64;
        let v2 = vn[n - 2] as u64;

        for j in (0..=m).rev() {
            let u_hi = ((un[j + n] as u64) << 32) | (un[j + n - 1] as u64);
            let mut qhat = u_hi / v1;
            let mut rhat = u_hi % v1;
            let u_lo = un[j + n - 2] as u128;
            while qhat >= (1u64 << 32)
                || (qhat as u128) * (v2 as u128) > (((rhat as u128) << 32) | u_lo)
            {
                qhat -= 1;
                rhat += v1;
                if rhat >= (1u64 << 32) {
                    break;
                }
            }

            let mut mul_carry: u64 = 0;
            let mut sub_borrow: u64 = 0;
            for i in 0..n {
                let prod = qhat * (vn[i] as u64) + mul_carry;
                mul_carry = prod >> 32;
                let p_lo = prod as u32 as u64;
                let u_val = un[j + i] as u64;
                let sub = p_lo + sub_borrow;
                if u_val >= sub {
                    un[j + i] = (u_val - sub) as u32;
                    sub_borrow = 0;
                } else {
                    un[j + i] = ((1u64 << 32) + u_val - sub) as u32;
                    sub_borrow = 1;
                }
            }
            let u_top = un[j + n] as u64;
            let sub_top = mul_carry + sub_borrow;
            let underflow = u_top < sub_top;
            if underflow {
                un[j + n] = ((1u64 << 32) + u_top - sub_top) as u32;
                qhat -= 1;
                let mut carry: u64 = 0;
                for i in 0..n {
                    let s = (un[j + i] as u64) + (vn[i] as u64) + carry;
                    un[j + i] = s as u32;
                    carry = s >> 32;
                }
                un[j + n] = un[j + n].wrapping_add(carry as u32);
            } else {
                un[j + n] = (u_top - sub_top) as u32;
            }
            q[j] = qhat as u32;
        }

        let mut quot = Self { limbs: q };
        quot.norm();
        un.truncate(n);
        let mut rem_shifted = Self { limbs: un };
        rem_shifted.norm();
        let rem = rem_shifted.shr_bits(shift);
        (quot, rem)
    }

    pub fn gcd(a: &Self, b: &Self) -> Self {
        if a.is_zero() {
            return b.clone();
        }
        if b.is_zero() {
            return a.clone();
        }
        if let (Some(x), Some(y)) = (a.to_u128(), b.to_u128()) {
            return Self::from_u128(gcd_u128(x, y));
        }
        let mut x = a.clone();
        let mut y = b.clone();
        while !y.is_zero() {
            if let (Some(xu), Some(yu)) = (x.to_u128(), y.to_u128()) {
                return Self::from_u128(gcd_u128(xu, yu));
            }
            let (_, r) = x.div_rem(&y);
            x = y;
            y = r;
        }
        x
    }

    pub fn lcm(a: &Self, b: &Self) -> Self {
        if a.is_zero() || b.is_zero() {
            return Self::zero();
        }
        let g = Self::gcd(a, b);
        let (q, _) = a.div_rem(&g);
        q.mul_ref(b)
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul_ref(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul_ref(&base);
            }
        }
        acc
    }

    pub fn parse_dec(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if s.is_empty() {
            return Err("empty decimal integer".into());
        }
        let mut acc = Self::zero();
        let bytes = s.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let chunk_end = (i + 9).min(bytes.len());
            let mut val: u32 = 0;
            let mut mult: u32 = 1;
            for &ch in &bytes[i..chunk_end] {
                if !ch.is_ascii_digit() {
                    return Err(format!("invalid decimal digit in {s:?}"));
                }
                val = val * 10 + (ch - b'0') as u32;
                mult *= 10;
            }
            acc = acc.mul_u32(mult).add_ref(&Self::from_u64(val as u64));
            i = chunk_end;
        }
        Ok(acc)
    }

    pub fn to_dec_string(&self) -> String {
        if self.is_zero() {
            return "0".into();
        }
        if let Some(v) = self.to_u128() {
            return v.to_string();
        }
        let mut cur = self.clone();
        let mut chunks: Vec<u32> = Vec::new();
        while !cur.is_zero() {
            let (q, r) = cur.div_rem_u32(1_000_000_000);
            chunks.push(r);
            cur = q;
        }
        let mut out = String::with_capacity(chunks.len() * 9);
        if let Some(&top) = chunks.last() {
            out.push_str(&top.to_string());
        }
        for &c in chunks[..chunks.len() - 1].iter().rev() {
            use std::fmt::Write;
            let _ = write!(&mut out, "{:09}", c);
        }
        out
    }

    pub fn to_f64(&self) -> f64 {
        let bl = self.bit_len();
        if bl == 0 {
            return 0.0;
        }
        if bl <= 64 {
            return self.to_u64().unwrap() as f64;
        }
        let shift = bl - 53;
        let top = self.shr_bits(shift).to_u64().unwrap() as f64;
        top * (2.0f64).powi(shift as i32)
    }
}

impl Ord for BigUint {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => {
                for i in (0..self.limbs.len()).rev() {
                    match self.limbs[i].cmp(&other.limbs[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }
}

impl PartialOrd for BigUint {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_dec_string())
    }
}

impl fmt::Debug for BigUint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_dec_string())
    }
}

/// Arbitrary-precision signed integer.
#[derive(Clone, Eq, PartialEq, Hash, Default)]
pub struct BigInt {
    pub neg: bool,
    pub mag: BigUint,
}

impl BigInt {
    #[inline]
    pub fn zero() -> Self {
        Self {
            neg: false,
            mag: BigUint::zero(),
        }
    }

    #[inline]
    pub fn one() -> Self {
        Self {
            neg: false,
            mag: BigUint::one(),
        }
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    #[inline]
    pub fn is_negative(&self) -> bool {
        self.neg && !self.mag.is_zero()
    }

    pub fn from_biguint(mag: BigUint, neg: bool) -> Self {
        if mag.is_zero() {
            Self::zero()
        } else {
            Self { neg, mag }
        }
    }

    pub fn from_i64(v: i64) -> Self {
        Self::from_biguint(BigUint::from_u64(v.unsigned_abs()), v < 0)
    }

    pub fn from_i128(v: i128) -> Self {
        Self::from_biguint(BigUint::from_u128(v.unsigned_abs()), v < 0)
    }

    pub fn to_i128(&self) -> Option<i128> {
        let u = self.mag.to_u128()?;
        if self.neg {
            if u == (i128::MAX as u128) + 1 {
                Some(i128::MIN)
            } else if u <= i128::MAX as u128 {
                Some(-(u as i128))
            } else {
                None
            }
        } else if u <= i128::MAX as u128 {
            Some(u as i128)
        } else {
            None
        }
    }

    pub fn neg_ref(&self) -> Self {
        if self.mag.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag.clone(),
            }
        }
    }

    pub fn abs_uint(&self) -> &BigUint {
        &self.mag
    }

    pub fn add_ref(&self, other: &Self) -> Self {
        if self.neg == other.neg {
            Self::from_biguint(self.mag.add_ref(&other.mag), self.neg)
        } else {
            match self.mag.cmp(&other.mag) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => Self::from_biguint(self.mag.sub_ref(&other.mag), self.neg),
                Ordering::Less => Self::from_biguint(other.mag.sub_ref(&self.mag), other.neg),
            }
        }
    }

    pub fn sub_ref(&self, other: &Self) -> Self {
        self.add_ref(&other.neg_ref())
    }

    pub fn mul_ref(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            Self::zero()
        } else {
            Self::from_biguint(self.mag.mul_ref(&other.mag), self.neg ^ other.neg)
        }
    }

    /// Euclidean remainder modulo positive `m` (always in `0..m`).
    pub fn rem_euclid_uint(&self, m: &BigUint) -> BigUint {
        let (_, r) = self.mag.div_rem(m);
        if r.is_zero() || !self.neg {
            r
        } else {
            m.sub_ref(&r)
        }
    }

    pub fn parse_dec(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if let Some(rest) = s.strip_prefix('-') {
            Ok(Self::from_biguint(BigUint::parse_dec(rest)?, true))
        } else if let Some(rest) = s.strip_prefix('+') {
            Ok(Self::from_biguint(BigUint::parse_dec(rest)?, false))
        } else {
            Ok(Self::from_biguint(BigUint::parse_dec(s)?, false))
        }
    }
}

/// Modular inverse `a^-1 mod m` for `BigUint`, assuming `gcd(a, m) == 1` and `m > 1`.
pub fn mod_inv_biguint(a: &BigUint, m: &BigUint) -> Option<BigUint> {
    if m.is_one() {
        return Some(BigUint::zero());
    }
    let mut old_r = BigInt::from_biguint(a.clone(), false);
    let mut r = BigInt::from_biguint(m.clone(), false);
    let mut old_s = BigInt::one();
    let mut s = BigInt::zero();
    while !r.is_zero() {
        // old_r and r are always >= 0 here
        let (q_u, rem_u) = old_r.mag.div_rem(&r.mag);
        let q = BigInt::from_biguint(q_u, false);
        old_r = r;
        r = BigInt::from_biguint(rem_u, false);
        let ns = old_s.sub_ref(&q.mul_ref(&s));
        old_s = s;
        s = ns;
    }
    if !old_r.mag.is_one() {
        return None;
    }
    Some(old_s.rem_euclid_uint(m))
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_negative(), other.is_negative()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp(&other.mag),
            (true, true) => other.mag.cmp(&self.mag),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_negative() {
            f.write_str("-")?;
        }
        write!(f, "{}", self.mag)
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Exact reduced rational number `num / den` (`den > 0`, `gcd(|num|, den) == 1`).
#[derive(Clone, Eq, PartialEq, Hash)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigUint,
}

impl Default for BigRat {
    fn default() -> Self {
        Self::zero()
    }
}

impl BigRat {
    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigUint::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigUint::one(),
        }
    }

    pub fn new(num: BigInt, den: BigUint) -> Self {
        assert!(!den.is_zero(), "BigRat denominator cannot be zero");
        if num.is_zero() {
            return Self::zero();
        }
        let g = BigUint::gcd(&num.mag, &den);
        if g.is_one() {
            Self { num, den }
        } else {
            let (qn, _) = num.mag.div_rem(&g);
            let (qd, _) = den.div_rem(&g);
            Self {
                num: BigInt::from_biguint(qn, num.neg),
                den: qd,
            }
        }
    }

    pub fn from_i128(n: i128, d: i128) -> Self {
        assert!(d != 0, "BigRat denominator cannot be zero");
        let (nn, dd) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd_u128(nn.unsigned_abs(), dd.unsigned_abs());
        let mag = BigUint::from_u128(nn.unsigned_abs() / g);
        let den = BigUint::from_u128(dd.unsigned_abs() / g);
        Self {
            num: BigInt::from_biguint(mag, nn < 0),
            den,
        }
    }

    pub fn from_int(n: BigInt) -> Self {
        Self {
            num: n,
            den: BigUint::one(),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn parse_str(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if let Some((a, b)) = s.split_once('/') {
            let num = BigInt::parse_dec(a)?;
            let den_i = BigInt::parse_dec(b)?;
            if den_i.is_zero() {
                return Err("zero denominator".into());
            }
            let num = if den_i.is_negative() {
                num.neg_ref()
            } else {
                num
            };
            Ok(Self::new(num, den_i.mag))
        } else {
            Ok(Self::from_int(BigInt::parse_dec(s)?))
        }
    }

    pub fn add_ref(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        let g = BigUint::gcd(&self.den, &other.den);
        let (d1, _) = self.den.div_rem(&g);
        let (d2, _) = other.den.div_rem(&g);
        let t1 = self.num.mul_ref(&BigInt::from_biguint(d2.clone(), false));
        let t2 = other.num.mul_ref(&BigInt::from_biguint(d1, false));
        let num = t1.add_ref(&t2);
        let den = self.den.mul_ref(&d2);
        Self::new(num, den)
    }

    pub fn sub_ref(&self, other: &Self) -> Self {
        self.add_ref(&Self {
            num: other.num.neg_ref(),
            den: other.den.clone(),
        })
    }

    pub fn mul_ref(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let g1 = BigUint::gcd(&self.num.mag, &other.den);
        let g2 = BigUint::gcd(&other.num.mag, &self.den);
        let (n1, _) = self.num.mag.div_rem(&g1);
        let (d2, _) = other.den.div_rem(&g1);
        let (n2, _) = other.num.mag.div_rem(&g2);
        let (d1, _) = self.den.div_rem(&g2);
        Self {
            num: BigInt::from_biguint(n1.mul_ref(&n2), self.num.neg ^ other.num.neg),
            den: d1.mul_ref(&d2),
        }
    }

    pub fn div_ref(&self, other: &Self) -> Self {
        assert!(!other.is_zero(), "BigRat division by zero");
        let inv = Self {
            num: BigInt::from_biguint(other.den.clone(), other.num.neg),
            den: other.num.mag.clone(),
        };
        self.mul_ref(&inv)
    }

    pub fn to_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let sign = if self.num.neg { -1.0 } else { 1.0 };
        let nb = self.num.mag.bit_len() as isize;
        let db = self.den.bit_len() as isize;
        // Scale numerator so quotient has ~60 significant bits
        let shift = (60 - (nb - db)).max(0) as usize;
        let scaled = self.num.mag.shl_bits(shift);
        let (q, _) = scaled.div_rem(&self.den);
        sign * q.to_f64() * (2.0f64).powi(-(shift as i32))
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = self
            .num
            .mul_ref(&BigInt::from_biguint(other.den.clone(), false));
        let rhs = other
            .num
            .mul_ref(&BigInt::from_biguint(self.den.clone(), false));
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for BigRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl Add for BigRat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.add_ref(&rhs)
    }
}
impl Sub for BigRat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.sub_ref(&rhs)
    }
}
impl Mul for BigRat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.mul_ref(&rhs)
    }
}
impl Div for BigRat {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self.div_ref(&rhs)
    }
}
impl Neg for BigRat {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            num: self.num.neg_ref(),
            den: self.den,
        }
    }
}
impl Rem for BigUint {
    type Output = Self;
    fn rem(self, rhs: Self) -> Self {
        self.div_rem(&rhs).1
    }
}

/// Fast exact prime factorization of a positive `BigUint` as sorted `(prime, exponent)` pairs.
pub fn factor_biguint(n: &BigUint) -> Vec<(BigUint, u32)> {
    assert!(!n.is_zero());
    if n.is_one() {
        return Vec::new();
    }
    if let Some(u) = n.to_u128() {
        return factor_u128(u)
            .into_iter()
            .map(|(p, e)| (BigUint::from_u128(p), e))
            .collect();
    }
    let mut rem = n.clone();
    let mut out: Vec<(BigUint, u32)> = Vec::new();
    // Factor out 2 first
    let tz = rem.trailing_zeros();
    if tz > 0 {
        out.push((BigUint::from_u64(2), tz as u32));
        rem = rem.shr_bits(tz);
    }
    let mut p: u32 = 3;
    while !rem.is_one() {
        if let Some(u) = rem.to_u128() {
            for (fp, fe) in factor_u128(u) {
                out.push((BigUint::from_u128(fp), fe));
            }
            break;
        }
        let mut e = 0u32;
        loop {
            let (q, r) = rem.div_rem_u32(p);
            if r == 0 {
                rem = q;
                e += 1;
            } else {
                break;
            }
        }
        if e > 0 {
            out.push((BigUint::from_u64(p as u64), e));
        }
        if p > 10_000_000 {
            if !rem.is_one() {
                out.push((rem, 1));
            }
            break;
        }
        p += 2;
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

fn mul_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    // Russian peasant / 64-bit split safe for all u128
    if a <= u64::MAX as u128 && b <= u64::MAX as u128 {
        return (a * b) % m;
    }
    let mut res = 0u128;
    let mut x = a % m;
    let mut y = b;
    while y > 0 {
        if y & 1 == 1 {
            res = if res >= m - x { res - (m - x) } else { res + x };
        }
        y >>= 1;
        if y > 0 {
            x = if x >= m - x { x - (m - x) } else { x + x };
        }
    }
    res
}

fn pow_mod_u128(mut a: u128, mut e: u128, m: u128) -> u128 {
    let mut res = 1u128;
    a %= m;
    while e > 0 {
        if e & 1 == 1 {
            res = mul_mod_u128(res, a, m);
        }
        e >>= 1;
        if e > 0 {
            a = mul_mod_u128(a, a, m);
        }
    }
    res
}

fn is_prime_u128(n: u128) -> bool {
    if n < 2 {
        return false;
    }
    for &p in &[2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let s = d.trailing_zeros();
    d >>= s;
    for &a in &[2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if a >= n {
            continue;
        }
        let mut x = pow_mod_u128(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut comp = true;
        for _ in 1..s {
            x = mul_mod_u128(x, x, n);
            if x == n - 1 {
                comp = false;
                break;
            }
        }
        if comp {
            return false;
        }
    }
    true
}

fn pollard_rho_u128(n: u128) -> u128 {
    if n % 2 == 0 {
        return 2;
    }
    for c in 1u128.. {
        let f = |x: u128| {
            let sq = mul_mod_u128(x, x, n);
            if sq >= n - c {
                sq - (n - c)
            } else {
                sq + c
            }
        };
        let mut x = 2u128;
        let mut y = 2u128;
        let mut d = 1u128;
        while d == 1 {
            x = f(x);
            y = f(f(y));
            let diff = x.abs_diff(y);
            d = gcd_u128(diff, n);
        }
        if d != n {
            return d;
        }
    }
    n
}

fn factor_u128_rec(n: u128, out: &mut Vec<u128>) {
    if n <= 1 {
        return;
    }
    if is_prime_u128(n) {
        out.push(n);
        return;
    }
    let d = pollard_rho_u128(n);
    factor_u128_rec(d, out);
    factor_u128_rec(n / d, out);
}

pub fn factor_u128(mut n: u128) -> Vec<(u128, u32)> {
    let mut facs: Vec<(u128, u32)> = Vec::new();
    for p in [2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut e = 0u32;
        while n % p == 0 {
            n /= p;
            e += 1;
        }
        if e > 0 {
            facs.push((p, e));
        }
    }
    let mut d = 41u128;
    while d * d <= n && d <= 10_000 {
        let mut e = 0u32;
        while n % d == 0 {
            n /= d;
            e += 1;
        }
        if e > 0 {
            facs.push((d, e));
        }
        d += 2;
    }
    if n > 1 {
        let mut rest = Vec::new();
        factor_u128_rec(n, &mut rest);
        rest.sort_unstable();
        for p in rest {
            if let Some(last) = facs.last_mut() {
                if last.0 == p {
                    last.1 += 1;
                    continue;
                }
            }
            facs.push((p, 1));
        }
    }
    facs.sort_by_key(|x| x.0);
    facs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_div_floor_python_semantics() {
        assert_eq!(div_floor_i128(7, 3), 2);
        assert_eq!(div_floor_i128(-7, 3), -3);
        assert_eq!(div_floor_i128(7, -3), -3);
        assert_eq!(div_floor_i128(-7, -3), 2);
        assert_eq!(div_floor_i128(-6, 3), -2);
        assert_eq!(div_floor_i128(6, -3), -2);
        assert_eq!(div_mod_floor_i128(-1, 4), (-1, 3));
        assert_eq!(div_mod_floor_i128(5, 4), (1, 1));
    }

    #[test]
    fn test_biguint_div_rem_multi_limb() {
        let mut state: u64 = 0x1234_5678_9abc_def0;
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            state
        };
        for _ in 0..200 {
            let na = (next() % 6 + 2) as usize;
            let nb = (next() % 4 + 1) as usize;
            let mut a = BigUint {
                limbs: (0..na).map(|_| next() as u32).collect(),
            };
            let mut b = BigUint {
                limbs: (0..nb).map(|_| next() as u32).collect(),
            };
            a.norm();
            b.norm();
            if b.is_zero() {
                b = BigUint::one();
            }
            let (q, r) = a.div_rem(&b);
            assert!(r < b);
            assert_eq!(q.mul_ref(&b).add_ref(&r), a);
        }
    }

    #[test]
    fn test_bigrat_and_factor() {
        let a = BigRat::parse_str("13074379/36864000").unwrap();
        let b = BigRat::parse_str("7/36").unwrap();
        let c = BigRat::parse_str("577/122880").unwrap();
        let d = BigRat::parse_str("637031/4096000").unwrap();
        assert_eq!(b.add_ref(&c).add_ref(&d), a);
        assert_eq!(a.to_string(), "13074379/36864000");
        assert_eq!(factor_u128(36864000), vec![(2, 15), (3, 2), (5, 3)]);
    }
}
