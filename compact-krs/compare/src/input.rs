//! Parser for `.compact` (syntax/check-only) and `.compact-test` (execution envelope, M2.2).
//!
//! Envelope grammar:
//! ```text
//! @run <entry> ( <val>, ... ) [@witnesses [ <name> = <val>, ... ]] @contract
//! <Compact contract source>
//! ```

#[derive(Debug, Clone)]
pub enum RawVal {
    Bool(bool),
    /// Non-negative integer literal (decimal string, already parsed from dec/hex/bin/oct).
    Nat(String),
    /// Negated integer literal `-<nat>` (decimal string of magnitude).
    NegNat(String),
    /// Explicit byte sequence `@bytes [ b0, b1, ... ]` or string literal.
    Bytes(Vec<u8>),
    /// Tuple or vector literal `[ v0, v1, ... ]`.
    Tuple(Vec<RawVal>),
    /// Enum variant literal `EnumName.Variant`.
    Enum {
        enum_name: String,
        variant: String,
    },
    /// Struct literal `StructName { field: val, ... }`.
    Struct {
        name: String,
        fields: Vec<(String, RawVal)>,
    },
}

#[derive(Debug, Clone)]
pub struct WitnessEvent {
    pub name: String,
    pub value: RawVal,
}

#[derive(Debug, Clone)]
pub enum ParsedInput {
    ContractOnly(String),
    ExecTest {
        entry: String,
        args: Vec<RawVal>,
        witnesses: Vec<WitnessEvent>,
        contract: String,
    },
}

pub fn parse_input(text: &str) -> Result<ParsedInput, String> {
    let mut p = Parser::new(text);
    p.skip_ws_and_comments()?;
    if !p.starts_with("@run") || !p.is_boundary_after(4) {
        return Ok(ParsedInput::ContractOnly(text.to_owned()));
    }
    p.advance(4);
    p.skip_ws_and_comments()?;
    let entry = p.parse_ident()?;
    p.skip_ws_and_comments()?;
    p.expect_char('(')?;
    let args = p.parse_val_list(')')?;
    p.skip_ws_and_comments()?;

    let mut witnesses = Vec::new();
    if p.starts_with("@witnesses") && p.is_boundary_after(10) {
        p.advance(10);
        p.skip_ws_and_comments()?;
        p.expect_char('[')?;
        p.skip_ws_and_comments()?;
        if !p.peek_char(']') {
            loop {
                p.skip_ws_and_comments()?;
                let wname = p.parse_ident()?;
                p.skip_ws_and_comments()?;
                p.expect_char('=')?;
                p.skip_ws_and_comments()?;
                let val = p.parse_val()?;
                witnesses.push(WitnessEvent {
                    name: wname,
                    value: val,
                });
                p.skip_ws_and_comments()?;
                if p.peek_char(',') {
                    p.advance(1);
                    p.skip_ws_and_comments()?;
                    if p.peek_char(']') {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        p.expect_char(']')?;
        p.skip_ws_and_comments()?;
    }

    if !p.starts_with("@contract") || !p.is_boundary_after(9) {
        return Err("expected `@contract` in .compact-test envelope".to_owned());
    }
    p.advance(9);
    let contract = p.rest().to_owned();
    Ok(ParsedInput::ExecTest {
        entry,
        args,
        witnesses,
        contract,
    })
}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self { src, pos: 0 }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn starts_with(&self, s: &str) -> bool {
        self.rest().starts_with(s)
    }

    fn is_boundary_after(&self, n: usize) -> bool {
        match self.rest().as_bytes().get(n) {
            None => true,
            Some(&b) => !(b.is_ascii_alphanumeric() || b == b'_' || b == b'$'),
        }
    }

    fn peek_char(&self, c: char) -> bool {
        self.rest().starts_with(c)
    }

    fn peek_ident_start(&self) -> bool {
        match self.src.as_bytes().get(self.pos) {
            Some(&b) => b.is_ascii_alphabetic() || b == b'_' || b == b'$',
            None => false,
        }
    }

    fn advance(&mut self, n: usize) {
        self.pos += n;
    }

    fn expect_char(&mut self, c: char) -> Result<(), String> {
        if self.peek_char(c) {
            self.pos += c.len_utf8();
            Ok(())
        } else {
            Err(format!("expected `{c}` at byte {}", self.pos))
        }
    }

    fn skip_ws_and_comments(&mut self) -> Result<(), String> {
        loop {
            let bytes = self.src.as_bytes();
            while self.pos < bytes.len() && bytes[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
            if self.starts_with("//") {
                self.pos += 2;
                while self.pos < bytes.len() && bytes[self.pos] != b'\n' {
                    self.pos += 1;
                }
                continue;
            }
            if self.starts_with("/*") {
                self.pos += 2;
                let mut closed = false;
                while self.pos + 1 < bytes.len() {
                    if bytes[self.pos] == b'/' && bytes[self.pos + 1] == b'*' {
                        return Err("nested block comment".to_owned());
                    }
                    if bytes[self.pos] == b'*' && bytes[self.pos + 1] == b'/' {
                        self.pos += 2;
                        closed = true;
                        break;
                    }
                    self.pos += 1;
                }
                if !closed {
                    return Err("unterminated block comment".to_owned());
                }
                continue;
            }
            break;
        }
        Ok(())
    }

    fn parse_ident(&mut self) -> Result<String, String> {
        let bytes = self.src.as_bytes();
        let start = self.pos;
        if start >= bytes.len()
            || !(bytes[start].is_ascii_alphabetic() || bytes[start] == b'_' || bytes[start] == b'$')
        {
            return Err(format!("expected identifier at byte {start}"));
        }
        self.pos += 1;
        while self.pos < bytes.len()
            && (bytes[self.pos].is_ascii_alphanumeric()
                || bytes[self.pos] == b'_'
                || bytes[self.pos] == b'$')
        {
            self.pos += 1;
        }
        Ok(self.src[start..self.pos].to_owned())
    }

    fn parse_val_list(&mut self, close: char) -> Result<Vec<RawVal>, String> {
        let mut out = Vec::new();
        self.skip_ws_and_comments()?;
        if !self.peek_char(close) {
            loop {
                self.skip_ws_and_comments()?;
                out.push(self.parse_val()?);
                self.skip_ws_and_comments()?;
                if self.peek_char(',') {
                    self.advance(1);
                    self.skip_ws_and_comments()?;
                    if self.peek_char(close) {
                        break;
                    }
                } else {
                    break;
                }
            }
        }
        self.expect_char(close)?;
        Ok(out)
    }

    fn parse_val(&mut self) -> Result<RawVal, String> {
        self.skip_ws_and_comments()?;
        if self.starts_with("true") && self.is_boundary_after(4) {
            self.advance(4);
            return Ok(RawVal::Bool(true));
        }
        if self.starts_with("false") && self.is_boundary_after(5) {
            self.advance(5);
            return Ok(RawVal::Bool(false));
        }
        if self.starts_with("@bytes") && self.is_boundary_after(6) {
            self.advance(6);
            self.skip_ws_and_comments()?;
            self.expect_char('[')?;
            let items = self.parse_val_list(']')?;
            let mut bs = Vec::with_capacity(items.len());
            for item in items {
                match item {
                    RawVal::Nat(s) => {
                        let b: u8 = s
                            .parse()
                            .map_err(|_| format!("byte literal out of range: {s}"))?;
                        bs.push(b);
                    }
                    _ => return Err("expected byte integer inside `@bytes[...]`".to_owned()),
                }
            }
            return Ok(RawVal::Bytes(bs));
        }
        if self.peek_char('[') {
            self.advance(1);
            let elems = self.parse_val_list(']')?;
            return Ok(RawVal::Tuple(elems));
        }
        if self.peek_char('"') || self.peek_char('\'') {
            let bytes = self.parse_string_bytes()?;
            return Ok(RawVal::Bytes(bytes));
        }
        if self.peek_char('-') {
            self.advance(1);
            self.skip_ws_and_comments()?;
            let nat = self.parse_nat_decimal()?;
            return Ok(RawVal::NegNat(nat));
        }
        if self.peek_ident_start() {
            let name = self.parse_ident()?;
            self.skip_ws_and_comments()?;
            if self.peek_char('.') {
                self.advance(1);
                self.skip_ws_and_comments()?;
                let variant = self.parse_ident()?;
                return Ok(RawVal::Enum {
                    enum_name: name,
                    variant,
                });
            }
            if self.peek_char('{') {
                self.advance(1);
                let mut fields = Vec::new();
                self.skip_ws_and_comments()?;
                if !self.peek_char('}') {
                    loop {
                        self.skip_ws_and_comments()?;
                        let fname = self.parse_ident()?;
                        self.skip_ws_and_comments()?;
                        self.expect_char(':')?;
                        self.skip_ws_and_comments()?;
                        let fval = self.parse_val()?;
                        fields.push((fname, fval));
                        self.skip_ws_and_comments()?;
                        if self.peek_char(',') {
                            self.advance(1);
                            self.skip_ws_and_comments()?;
                            if self.peek_char('}') {
                                break;
                            }
                        } else {
                            break;
                        }
                    }
                }
                self.expect_char('}')?;
                return Ok(RawVal::Struct { name, fields });
            }
            return Err(format!("unexpected bare identifier `{name}` in test value"));
        }
        let nat = self.parse_nat_decimal()?;
        Ok(RawVal::Nat(nat))
    }

    fn parse_nat_decimal(&mut self) -> Result<String, String> {
        let bytes = self.src.as_bytes();
        let start = self.pos;
        if start >= bytes.len() || !bytes[start].is_ascii_digit() {
            return Err(format!("expected number at byte {start}"));
        }
        if bytes[start] == b'0' && start + 1 < bytes.len() {
            match bytes[start + 1] {
                b'x' | b'X' => {
                    self.pos += 2;
                    let dstart = self.pos;
                    while self.pos < bytes.len() && bytes[self.pos].is_ascii_hexdigit() {
                        self.pos += 1;
                    }
                    if self.pos == dstart {
                        return Err("empty hex literal".to_owned());
                    }
                    return radix_to_decimal(&self.src[dstart..self.pos], 16);
                }
                b'b' | b'B' => {
                    self.pos += 2;
                    let dstart = self.pos;
                    while self.pos < bytes.len() && matches!(bytes[self.pos], b'0' | b'1') {
                        self.pos += 1;
                    }
                    if self.pos == dstart {
                        return Err("empty binary literal".to_owned());
                    }
                    return radix_to_decimal(&self.src[dstart..self.pos], 2);
                }
                b'o' | b'O' => {
                    self.pos += 2;
                    let dstart = self.pos;
                    while self.pos < bytes.len() && matches!(bytes[self.pos], b'0'..=b'7') {
                        self.pos += 1;
                    }
                    if self.pos == dstart {
                        return Err("empty octal literal".to_owned());
                    }
                    return radix_to_decimal(&self.src[dstart..self.pos], 8);
                }
                _ => {}
            }
        }
        while self.pos < bytes.len() && bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let raw = &self.src[start..self.pos];
        let trimmed = raw.trim_start_matches('0');
        Ok(if trimmed.is_empty() {
            "0".to_owned()
        } else {
            trimmed.to_owned()
        })
    }

    fn parse_string_bytes(&mut self) -> Result<Vec<u8>, String> {
        let bytes = self.src.as_bytes();
        let quote = bytes[self.pos];
        self.pos += 1;
        let mut out = Vec::new();
        while self.pos < bytes.len() {
            let b = bytes[self.pos];
            self.pos += 1;
            if b == quote {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= bytes.len() {
                    return Err("unterminated escape in string".to_owned());
                }
                let esc = bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'n' => out.push(b'\n'),
                    b'r' => out.push(b'\r'),
                    b't' => out.push(b'\t'),
                    b'0' => out.push(0),
                    b'\\' => out.push(b'\\'),
                    b'"' => out.push(b'"'),
                    b'\'' => out.push(b'\''),
                    other => out.push(other),
                }
            } else {
                out.push(b);
            }
        }
        Err("unterminated string literal".to_owned())
    }
}

fn radix_to_decimal(digits: &str, radix: u32) -> Result<String, String> {
    let mut dec = vec![0u8];
    for ch in digits.chars() {
        let d = ch
            .to_digit(radix)
            .ok_or_else(|| format!("invalid digit `{ch}` for base {radix}"))?;
        let mut carry = d;
        for slot in dec.iter_mut() {
            let v = (*slot as u32) * radix + carry;
            *slot = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            dec.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    Ok(dec.into_iter().rev().map(|d| (b'0' + d) as char).collect())
}
