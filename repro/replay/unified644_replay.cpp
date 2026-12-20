// Clean-room ISO C++20 independent verifier for Erdos #644 v1.2.0 (37/44):
// 1. Parses Initial/Response/Blocked, all 292 kill theorems, and the 1,101-leaf
//    FourTests.impossible rcases tree verbatim from pinned Erdos_644_37_44.lean.
// 2. Independently checks 100% branch exhaustiveness (331,776 active combinations,
//    663,552 including unused u9) and exact algebraic match of every leaf argument.
// 3. Proves integer infeasibility of every used kill lemma independently via
//    arbitrary-precision exact rational Farkas Simplex (+ exact integer B&B fallback)
//    with independent integer certificate verification (Y >= 0, Y^T A = 0, Y^T b < 0).
// 4. Verifies exact small-k dominance tables (k = 1..100,000), PropRDist cutoffs,
//    and explicit counterexamples to O(1/r) extrapolations (r = 15 static, r = 57 PG(2,7)).
// 5. Runs mandatory failing tamper/negative controls.
// Author: Keven Crick. Zero external dependencies.

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

// ---------- Minimal self-contained SHA-256 (FIPS 180-4) ----------
struct Sha256 {
    std::array<uint32_t, 8> h = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    uint64_t total_bits = 0;
    std::array<uint8_t, 64> buf{};
    size_t buf_len = 0;

    static constexpr std::array<uint32_t, 64> K = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };

    static inline uint32_t rotr(uint32_t x, unsigned n) { return (x >> n) | (x << (32u - n)); }

    void compress(const uint8_t* blk) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = (uint32_t(blk[4*i]) << 24) | (uint32_t(blk[4*i+1]) << 16) |
                   (uint32_t(blk[4*i+2]) << 8) | uint32_t(blk[4*i+3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], k=h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = k + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            k = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d;
        h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=k;
    }

    void update(const uint8_t* data, size_t len) {
        total_bits += uint64_t(len) * 8u;
        size_t pos = 0;
        if (buf_len > 0) {
            size_t take = std::min(64 - buf_len, len);
            std::copy_n(data, take, buf.data() + buf_len);
            buf_len += take;
            pos += take;
            if (buf_len == 64) { compress(buf.data()); buf_len = 0; }
        }
        while (pos + 64 <= len) { compress(data + pos); pos += 64; }
        if (pos < len) { buf_len = len - pos; std::copy_n(data + pos, buf_len, buf.data()); }
    }

    void update_str(const std::string& s) { update(reinterpret_cast<const uint8_t*>(s.data()), s.size()); }

    std::string hex_digest() {
        uint64_t bits = total_bits;
        uint8_t pad = 0x80u;
        update(&pad, 1);
        uint8_t zero = 0u;
        while (buf_len != 56) update(&zero, 1);
        uint8_t len_be[8];
        for (int i = 0; i < 8; ++i) len_be[i] = uint8_t((bits >> (56 - 8*i)) & 0xffu);
        update(len_be, 8);
        std::ostringstream os;
        os << std::hex << std::setfill('0');
        for (uint32_t v : h) os << std::setw(8) << v;
        return os.str();
    }
};

// ---------- Exact Arbitrary-Precision Signed Integer (base 10^9) ----------
struct BigInt {
    static constexpr uint32_t BASE = 1000000000u;
    int sign = 1; // +1 or -1; zero has sign = +1 and d empty
    std::vector<uint32_t> d;

    BigInt() = default;
    BigInt(int64_t v) {
        if (v < 0) {
            sign = -1;
            uint64_t uv = uint64_t(-(v + 1)) + 1ULL;
            while (uv > 0) { d.push_back(uint32_t(uv % BASE)); uv /= BASE; }
        } else if (v > 0) {
            uint64_t uv = uint64_t(v);
            while (uv > 0) { d.push_back(uint32_t(uv % BASE)); uv /= BASE; }
        }
    }

    bool is_zero() const { return d.empty(); }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 1;
    }

    BigInt abs() const { BigInt r = *this; r.sign = 1; return r; }
    BigInt operator-() const { BigInt r = *this; if (!r.is_zero()) r.sign = -r.sign; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return (a.d.size() < b.d.size()) ? -1 : 1;
        for (size_t i = a.d.size(); i > 0; --i) {
            if (a.d[i-1] != b.d[i-1]) return (a.d[i-1] < b.d[i-1]) ? -1 : 1;
        }
        return 0;
    }

    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t sum = carry + (i < a.d.size() ? a.d[i] : 0ULL) + (i < b.d.size() ? b.d[i] : 0ULL);
            r.d[i] = uint32_t(sum % BASE);
            carry = sum / BASE;
        }
        if (carry) r.d.push_back(uint32_t(carry));
        r.trim();
        return r;
    }

    // Assumes |a| >= |b|
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t diff = int64_t(a.d[i]) - borrow - (i < b.d.size() ? int64_t(b.d[i]) : 0LL);
            if (diff < 0) { diff += BASE; borrow = 1; } else borrow = 0;
            r.d[i] = uint32_t(diff);
        }
        r.trim();
        return r;
    }

    friend int cmp(const BigInt& a, const BigInt& b) {
        if (a.is_zero() && b.is_zero()) return 0;
        if (a.sign != b.sign) return (a.sign < b.sign) ? -1 : 1;
        return a.sign * cmp_abs(a, b);
    }

    friend bool operator==(const BigInt& a, const BigInt& b) { return cmp(a, b) == 0; }
    friend bool operator!=(const BigInt& a, const BigInt& b) { return cmp(a, b) != 0; }
    friend bool operator<(const BigInt& a, const BigInt& b) { return cmp(a, b) < 0; }
    friend bool operator<=(const BigInt& a, const BigInt& b) { return cmp(a, b) <= 0; }
    friend bool operator>(const BigInt& a, const BigInt& b) { return cmp(a, b) > 0; }
    friend bool operator>=(const BigInt& a, const BigInt& b) { return cmp(a, b) >= 0; }

    friend BigInt operator+(const BigInt& a, const BigInt& b) {
        if (a.sign == b.sign) {
            BigInt r = add_abs(a, b);
            if (!r.is_zero()) r.sign = a.sign;
            return r;
        }
        int c = cmp_abs(a, b);
        if (c == 0) return BigInt(0);
        if (c > 0) { BigInt r = sub_abs(a, b); r.sign = a.sign; return r; }
        BigInt r = sub_abs(b, a); r.sign = b.sign; return r;
    }

    friend BigInt operator-(const BigInt& a, const BigInt& b) { return a + (-b); }

    friend BigInt operator*(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return BigInt(0);
        BigInt r;
        r.sign = a.sign * b.sign;
        r.d.assign(a.d.size() + b.d.size(), 0);
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = a.d[i];
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t cur = uint64_t(r.d[i + j]) + ai * uint64_t(b.d[j]) + carry;
                r.d[i + j] = uint32_t(cur % BASE);
                carry = cur / BASE;
            }
            size_t k = i + b.d.size();
            while (carry > 0) {
                uint64_t cur = uint64_t(r.d[k]) + carry;
                r.d[k] = uint32_t(cur % BASE);
                carry = cur / BASE;
                ++k;
            }
        }
        r.trim();
        return r;
    }

    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a_in, const BigInt& b_in) {
        BigInt a = a_in.abs(), b = b_in.abs();
        if (b.is_zero()) throw std::runtime_error("BigInt division by zero");
        int c = cmp_abs(a, b);
        if (c < 0) return {BigInt(0), a};
        if (c == 0) return {BigInt(1), BigInt(0)};
        if (b.d.size() == 1) {
            uint64_t bv = b.d[0];
            BigInt q;
            q.d.resize(a.d.size(), 0);
            uint64_t rem = 0;
            for (size_t i = a.d.size(); i > 0; --i) {
                uint64_t cur = rem * BASE + a.d[i-1];
                q.d[i-1] = uint32_t(cur / bv);
                rem = cur % bv;
            }
            q.trim();
            return {q, BigInt(int64_t(rem))};
        }
        // Knuth-style binary search per base-10^9 limb
        BigInt q, rem;
        q.d.resize(a.d.size(), 0);
        for (size_t i = a.d.size(); i > 0; --i) {
            rem.d.insert(rem.d.begin(), a.d[i-1]);
            rem.trim();
            uint32_t lo = 0, hi = BASE - 1, best = 0;
            while (lo <= hi) {
                uint32_t mid = lo + (hi - lo) / 2;
                BigInt prod = b * BigInt(int64_t(mid));
                if (cmp_abs(prod, rem) <= 0) {
                    best = mid;
                    lo = mid + 1;
                } else {
                    if (mid == 0) break;
                    hi = mid - 1;
                }
            }
            q.d[i-1] = best;
            if (best > 0) rem = sub_abs(rem, b * BigInt(int64_t(best)));
        }
        q.trim();
        rem.trim();
        return {q, rem};
    }

    friend BigInt operator/(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_abs(a, b);
        if (!q.is_zero()) q.sign = a.sign * b.sign;
        return q;
    }

    friend BigInt operator%(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_abs(a, b);
        if (!r.is_zero()) r.sign = a.sign;
        return r;
    }

    static BigInt gcd(BigInt a, BigInt b) {
        a = a.abs(); b = b.abs();
        while (!b.is_zero()) {
            BigInt r = a % b;
            a = std::move(b);
            b = std::move(r);
        }
        return a;
    }

    std::string to_string() const {
        if (is_zero()) return "0";
        std::ostringstream os;
        if (sign < 0) os << '-';
        os << d.back();
        for (size_t i = d.size() - 1; i > 0; --i) {
            os << std::setw(9) << std::setfill('0') << d[i - 1];
        }
        return os.str();
    }
};

struct BigRat {
    BigInt num{0};
    BigInt den{1};

    BigRat() = default;
    BigRat(int64_t v) : num(v), den(1) {}
    BigRat(BigInt n, BigInt d) : num(std::move(n)), den(std::move(d)) { normalize(); }

    void normalize() {
        if (den.is_zero()) throw std::runtime_error("BigRat zero denominator");
        if (num.is_zero()) { den = BigInt(1); return; }
        if (den.sign < 0) { num = -num; den = -den; }
        BigInt g = BigInt::gcd(num, den);
        if (g > BigInt(1)) { num = num / g; den = den / g; }
    }

    bool is_zero() const { return num.is_zero(); }
    bool is_int() const { return den == BigInt(1); }
    BigRat operator-() const { BigRat r = *this; r.num = -r.num; return r; }

    friend bool operator==(const BigRat& a, const BigRat& b) { return a.num == b.num && a.den == b.den; }
    friend bool operator<(const BigRat& a, const BigRat& b) { return a.num * b.den < b.num * a.den; }
    friend bool operator<=(const BigRat& a, const BigRat& b) { return a.num * b.den <= b.num * a.den; }
    friend bool operator>(const BigRat& a, const BigRat& b) { return b < a; }

    friend BigRat operator+(const BigRat& a, const BigRat& b) {
        return BigRat(a.num * b.den + b.num * a.den, a.den * b.den);
    }
    friend BigRat operator-(const BigRat& a, const BigRat& b) {
        return BigRat(a.num * b.den - b.num * a.den, a.den * b.den);
    }
    friend BigRat operator*(const BigRat& a, const BigRat& b) {
        return BigRat(a.num * b.num, a.den * b.den);
    }
    friend BigRat operator/(const BigRat& a, const BigRat& b) {
        return BigRat(a.num * b.den, a.den * b.num);
    }
};

// ---------- Linear Inequality over the 21 FourTests Integer Variables ----------
constexpr int NVARS = 21;
const std::array<std::string, NVARS> VAR_NAMES = {
    "k", "t", "x", "y", "z",
    "Ah", "Ac", "Aa", "Ap", "Aq", "Ai", "Aj", "Ao",
    "Bh", "Bc", "Ba", "Bp", "Bq", "Bi", "Bj", "Bo"
};

int var_index(const std::string& name) {
    for (int i = 0; i < NVARS; ++i) {
        if (VAR_NAMES[size_t(i)] == name) return i;
    }
    throw std::runtime_error("Unknown variable: " + name);
}

struct LinExpr {
    std::array<int64_t, NVARS> c{};
    int64_t cst = 0;

    LinExpr operator+(const LinExpr& o) const {
        LinExpr r;
        for (int i = 0; i < NVARS; ++i) r.c[size_t(i)] = c[size_t(i)] + o.c[size_t(i)];
        r.cst = cst + o.cst;
        return r;
    }
    LinExpr operator-(const LinExpr& o) const {
        LinExpr r;
        for (int i = 0; i < NVARS; ++i) r.c[size_t(i)] = c[size_t(i)] - o.c[size_t(i)];
        r.cst = cst - o.cst;
        return r;
    }
    LinExpr operator-() const {
        LinExpr r;
        for (int i = 0; i < NVARS; ++i) r.c[size_t(i)] = -c[size_t(i)];
        r.cst = -cst;
        return r;
    }
    LinExpr scale(int64_t s) const {
        LinExpr r;
        for (int i = 0; i < NVARS; ++i) r.c[size_t(i)] = c[size_t(i)] * s;
        r.cst = cst * s;
        return r;
    }
    bool is_const() const {
        for (int i = 0; i < NVARS; ++i) if (c[size_t(i)] != 0) return false;
        return true;
    }
};

// Normalized integer inequality: sum_i a[i] * x_i <= b
struct LinIneq {
    std::array<int64_t, NVARS> a{};
    int64_t b = 0;

    bool operator==(const LinIneq& o) const { return a == o.a && b == o.b; }
};

struct ExprParser {
    const std::string& s;
    size_t pos = 0;

    explicit ExprParser(const std::string& str) : s(str) {}

    void skip_ws() {
        while (pos < s.size() && std::isspace(static_cast<unsigned char>(s[pos]))) ++pos;
    }

    LinExpr parse_expr() {
        LinExpr val = parse_term();
        while (true) {
            skip_ws();
            if (pos < s.size() && s[pos] == '+') { ++pos; val = val + parse_term(); }
            else if (pos < s.size() && s[pos] == '-') { ++pos; val = val - parse_term(); }
            else break;
        }
        return val;
    }

    LinExpr parse_term() {
        LinExpr val = parse_unary();
        while (true) {
            skip_ws();
            if (pos < s.size() && s[pos] == '*') {
                ++pos;
                LinExpr rhs = parse_unary();
                if (val.is_const()) val = rhs.scale(val.cst);
                else if (rhs.is_const()) val = val.scale(rhs.cst);
                else throw std::runtime_error("Non-linear product in expression: " + s);
            } else break;
        }
        return val;
    }

    LinExpr parse_unary() {
        skip_ws();
        if (pos < s.size() && s[pos] == '+') { ++pos; return parse_unary(); }
        if (pos < s.size() && s[pos] == '-') { ++pos; return -parse_unary(); }
        return parse_primary();
    }

    LinExpr parse_primary() {
        skip_ws();
        if (pos < s.size() && s[pos] == '(') {
            ++pos;
            LinExpr inner = parse_expr();
            skip_ws();
            if (pos >= s.size() || s[pos] != ')') throw std::runtime_error("Expected ')' in: " + s);
            ++pos;
            return inner;
        }
        if (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) {
            int64_t num = 0;
            while (pos < s.size() && std::isdigit(static_cast<unsigned char>(s[pos]))) {
                num = num * 10 + (s[pos] - '0');
                ++pos;
            }
            LinExpr r; r.cst = num; return r;
        }
        if (pos < s.size() && std::isalpha(static_cast<unsigned char>(s[pos]))) {
            size_t start = pos;
            while (pos < s.size() && std::isalnum(static_cast<unsigned char>(s[pos]))) ++pos;
            std::string name = s.substr(start, pos - start);
            LinExpr r; r.c[size_t(var_index(name))] = 1; return r;
        }
        throw std::runtime_error("Unexpected token at pos " + std::to_string(pos) + " in: " + s);
    }
};

LinIneq parse_ineq(const std::string& raw) {
    // Locate comparison operator: UTF-8 ≤ (\xe2\x89\xa4), ≥ (\xe2\x89\xa5), <=, >=, <, >
    std::string op;
    size_t op_pos = std::string::npos;
    size_t op_len = 0;
    const std::string LE_UTF8 = "\xe2\x89\xa4";
    const std::string GE_UTF8 = "\xe2\x89\xa5";

    for (size_t i = 0; i < raw.size(); ++i) {
        if (i + 3 <= raw.size() && raw.compare(i, 3, LE_UTF8) == 0) {
            op = "<="; op_pos = i; op_len = 3; break;
        }
        if (i + 3 <= raw.size() && raw.compare(i, 3, GE_UTF8) == 0) {
            op = ">="; op_pos = i; op_len = 3; break;
        }
        if (i + 2 <= raw.size() && raw.compare(i, 2, "<=") == 0) {
            op = "<="; op_pos = i; op_len = 2; break;
        }
        if (i + 2 <= raw.size() && raw.compare(i, 2, ">=") == 0) {
            op = ">="; op_pos = i; op_len = 2; break;
        }
        if (raw[i] == '<') { op = "<"; op_pos = i; op_len = 1; break; }
        if (raw[i] == '>') { op = ">"; op_pos = i; op_len = 1; break; }
    }
    if (op_pos == std::string::npos) throw std::runtime_error("No comparison op in: " + raw);

    std::string lhs_s = raw.substr(0, op_pos);
    std::string rhs_s = raw.substr(op_pos + op_len);
    ExprParser pl(lhs_s), pr(rhs_s);
    LinExpr L = pl.parse_expr();
    pl.skip_ws();
    if (pl.pos != lhs_s.size()) throw std::runtime_error("Trailing chars in LHS: " + raw);
    LinExpr R = pr.parse_expr();
    pr.skip_ws();
    if (pr.pos != rhs_s.size()) throw std::runtime_error("Trailing chars in RHS: " + raw);

    LinIneq out;
    if (op == "<=") {
        LinExpr diff = L - R;
        out.a = diff.c; out.b = -diff.cst;
    } else if (op == "<") {
        LinExpr diff = L - R;
        out.a = diff.c; out.b = -diff.cst - 1;
    } else if (op == ">=") {
        LinExpr diff = R - L;
        out.a = diff.c; out.b = -diff.cst;
    } else if (op == ">") {
        LinExpr diff = R - L;
        out.a = diff.c; out.b = -diff.cst - 1;
    }
    return out;
}

// ---------- Independent Algebraic Definition of u0..u55 ----------
// Each uK has 1 branch (non-disjunctive), 2 branches (u9,u19,u30,u40,u51), or 12 branches (u52..u55).
std::vector<std::vector<LinIneq>> build_canonical_u_table() {
    std::vector<std::vector<LinIneq>> U(56);
    auto add1 = [&](int idx, const std::string& expr) { U[size_t(idx)].push_back(parse_ineq(expr)); };

    // Initial k t x y z (u0..u9)
    add1(0, "3 <= k");
    add1(1, "44*t >= 37*k");
    add1(2, "19*t <= 16*k-1");
    add1(3, "x >= y");
    add1(4, "y >= z");
    add1(5, "z >= 0");
    add1(6, "2*x+y <= 2*k-t+1");
    add1(7, "2*y >= 2*t-k");
    add1(8, "z <= x+y+2*k-3*t-1");
    add1(9, "z >= x+t-k");
    add1(9, "z >= 5*t-4*k+x-y+1");

    auto add_response = [&](int base, const std::string& xv, const std::string& yv,
                            const std::string& hv, const std::string& cv, const std::string& av,
                            const std::string& pv, const std::string& qv, const std::string& iv,
                            const std::string& jv, const std::string& ov) {
        std::string g = "(k-t+z-" + xv + "+1)";
        add1(base + 0, "1 <= " + g);
        add1(base + 1, "0 <= " + hv);
        add1(base + 2, hv + " <= 4*(k-t)-" + xv);
        add1(base + 3, xv + " <= " + cv);
        add1(base + 4, cv + " <= k-" + yv + "-z+" + g);
        add1(base + 5, hv + " <= " + yv + "+" + cv + "-3*t+2*k-1");
        add1(base + 6, av + " <= k-" + xv + "-z");
        add1(base + 7, av + "+" + hv + "+" + cv + " <= k");
        add1(base + 8, "0 <= " + jv);
        add1(base + 9, jv + " <= " + g);
        add1(base + 9, jv + " <= " + yv + "+z+" + hv + "-t");
        add1(base + 10, xv + " <= " + pv);
        add1(base + 11, pv + " <= k-" + yv + "-z+" + jv);
        add1(base + 12, "0 <= " + iv);
        add1(base + 13, iv + " <= " + qv);
        add1(base + 14, qv + " <= 3*k-3*t-z+" + jv + "-1");
        add1(base + 15, qv + "+" + pv + "+" + ov + " <= k");
        add1(base + 16, ov + " <= k-" + xv + "-z");
        add1(base + 17, "2*t < " + xv + "+" + yv + "+" + av + "+(k-" + yv + "-z)+2*" + g + "+" + jv + "+" + qv + "-" + iv);
        add1(base + 18, "2*t < " + xv + "+" + yv + "+" + ov + "+(k-" + yv + "-z)+2*" + g + "+" + jv + "+" + qv + "-" + iv);
        add1(base + 19, "2*t < k+z+" + iv + "+" + jv + "+" + ov);
        add1(base + 20, "3*t < 2*k+" + iv + "+2*" + jv + "+" + ov);
        add1(base + 20, "2*t < k+" + xv + "+" + qv + "+" + jv);
    };

    // Response l (u10..u30) and r (u31..u51)
    add_response(10, "x", "y", "Ah", "Ac", "Aa", "Ap", "Aq", "Ai", "Aj", "Ao");
    add_response(31, "y", "x", "Bh", "Bc", "Ba", "Bp", "Bq", "Bi", "Bj", "Bo");

    auto add_blocked = [&](int idx, const std::string& xv, const std::string& yv,
                           const std::string& hv, const std::string& av,
                           const std::string& mv, const std::string& nv,
                           const std::string& ev, const std::string& rv) {
        std::string g = "(k-t+z-" + xv + "+1)";
        std::string v = "(k-" + xv + "-z)";
        std::string b = "(" + yv + "+" + av + "+2*" + g + "+" + hv + "+3*k-" + xv + "-4*t)";
        std::string w = "(6*t-5*k-" + g + ")";
        std::string l = "(t-" + xv + "-(k-" + yv + "-z)-" + g + "-" + rv + ")";
        add1(idx, "k+" + nv + " > t+" + xv + "+" + mv);
        add1(idx, mv + "+" + v + " > t");
        add1(idx, "k+" + nv + "+" + b + " > 2*t");
        add1(idx, "k+2*" + mv + " > 2*t");
        add1(idx, w + " < 0");
        add1(idx, "k-" + nv + "-" + ev + "-" + w + "+" + v + " > t");
        add1(idx, "2*k-" + mv + "-" + ev + "-" + w + "+" + b + " > 2*t");
        add1(idx, "3*k-2*" + nv + "-2*" + ev + "-2*" + w + " > 2*t");
        add1(idx, l + " < 0");
        add1(idx, "k-" + nv + "-" + ev + "-" + l + "+" + v + " > t");
        add1(idx, "2*k-" + mv + "-" + ev + "-" + l + "+" + b + " > 2*t");
        add1(idx, "3*k-2*" + nv + "-2*" + ev + "-2*" + l + " > 2*t");
    };

    // Blocked u52..u55
    add_blocked(52, "x", "y", "Ah", "Aa", "Bh", "Bc", "Ba", "(k-t+z-y+1)");
    add_blocked(53, "x", "y", "Ah", "Aa", "Bq", "Bp", "Bo", "Bj");
    add_blocked(54, "y", "x", "Bh", "Ba", "Ah", "Ac", "Aa", "(k-t+z-x+1)");
    add_blocked(55, "y", "x", "Bh", "Ba", "Aq", "Ap", "Ao", "Aj");

    return U;
}

// ---------- Exact Rational Farkas Simplex Solver ----------
// Checks whether {x in R^NVARS : A x <= b} is empty by solving the exact dual LP:
//   find y >= 0 (len m) s.t. A^T y = 0 and (-b)^T y = 1.
// Returns true and writes certified exact integer vector Y >= 0 with Y^T A = 0, Y^T b < 0
// if rationally infeasible. Otherwise returns false and writes a primal rational solution x_star.
bool solve_farkas_exact(
    const std::vector<LinIneq>& sys,
    std::vector<BigInt>& out_Y,
    std::array<BigRat, NVARS>& out_x_star
) {
    const int m = int(sys.size());
    // Active variables appearing in sys
    std::vector<int> active_vars;
    for (int j = 0; j < NVARS; ++j) {
        bool used = false;
        for (int i = 0; i < m; ++i) {
            if (sys[size_t(i)].a[size_t(j)] != 0) { used = true; break; }
        }
        if (used) active_vars.push_back(j);
    }
    const int R = int(active_vars.size()) + 1; // equality rows: A_act^T y = 0, (-b)^T y = 1
    const int N_tot = m + R; // y_0..y_{m-1} plus artificials s_0..s_{R-1}

    // Build Phase-I simplex tableau of size (R + 1) x (N_tot + 1)
    // Rows 0..R-1: constraint equations, RHS in col N_tot (all >= 0: 0..0, 1)
    // Row R: objective minimize sum(s_r) -> reduced costs c_j - c_B^T B^{-1} A_j
    // Initial basis is artificials m .. m+R-1 with c_B = (1,...,1).
    std::vector<std::vector<BigRat>> tab(size_t(R + 1), std::vector<BigRat>(size_t(N_tot + 1), BigRat(0)));
    std::vector<int> basis(static_cast<size_t>(R));

    for (int r = 0; r < R - 1; ++r) {
        int vj = active_vars[size_t(r)];
        for (int i = 0; i < m; ++i) {
            tab[size_t(r)][size_t(i)] = BigRat(sys[size_t(i)].a[size_t(vj)]);
        }
        tab[size_t(r)][size_t(m + r)] = BigRat(1);
        tab[size_t(r)][size_t(N_tot)] = BigRat(0);
        basis[size_t(r)] = m + r;
    }
    // Last row: (-b)^T y + s_{R-1} = 1
    for (int i = 0; i < m; ++i) {
        tab[size_t(R - 1)][size_t(i)] = BigRat(-sys[size_t(i)].b);
    }
    tab[size_t(R - 1)][size_t(m + R - 1)] = BigRat(1);
    tab[size_t(R - 1)][size_t(N_tot)] = BigRat(1);
    basis[size_t(R - 1)] = m + R - 1;

    // Initial reduced costs: c_j = 0 for j < m, 1 for j >= m; subtract sum of all R rows
    for (int j = 0; j < m; ++j) {
        BigRat s(0);
        for (int r = 0; r < R; ++r) s = s + tab[size_t(r)][size_t(j)];
        tab[size_t(R)][size_t(j)] = -s;
    }
    tab[size_t(R)][size_t(N_tot)] = BigRat(-1); // -(sum of RHS) = -1, so obj = -tab[R][N_tot] = +1

    // Bland's rule simplex loop
    const int MAX_PIVOTS = 50000;
    for (int iter = 0; iter < MAX_PIVOTS; ++iter) {
        // Choose smallest-index entering column with reduced cost < 0
        int enter = -1;
        for (int j = 0; j < N_tot; ++j) {
            if (tab[size_t(R)][size_t(j)].num.sign < 0 && !tab[size_t(R)][size_t(j)].is_zero()) {
                enter = j;
                break;
            }
        }
        if (enter < 0) break; // Optimal!

        // Minimum ratio test with Bland's tie-breaking on smallest basis variable index
        int leave = -1;
        BigRat best_ratio;
        for (int r = 0; r < R; ++r) {
            const BigRat& a_re = tab[size_t(r)][size_t(enter)];
            if (a_re.num.sign > 0 && !a_re.is_zero()) {
                BigRat ratio = tab[size_t(r)][size_t(N_tot)] / a_re;
                if (leave < 0 || ratio < best_ratio ||
                    (ratio == best_ratio && basis[size_t(r)] < basis[size_t(leave)])) {
                    leave = r;
                    best_ratio = ratio;
                }
            }
        }
        if (leave < 0) throw std::runtime_error("Phase-I simplex unbounded (impossible)");

        // Pivot on (leave, enter)
        BigRat piv = tab[size_t(leave)][size_t(enter)];
        for (int j = 0; j <= N_tot; ++j) {
            if (!tab[size_t(leave)][size_t(j)].is_zero()) {
                tab[size_t(leave)][size_t(j)] = tab[size_t(leave)][size_t(j)] / piv;
            }
        }
        for (int r = 0; r <= R; ++r) {
            if (r == leave) continue;
            BigRat factor = tab[size_t(r)][size_t(enter)];
            if (factor.is_zero()) continue;
            for (int j = 0; j <= N_tot; ++j) {
                if (!tab[size_t(leave)][size_t(j)].is_zero()) {
                    tab[size_t(r)][size_t(j)] = tab[size_t(r)][size_t(j)] - factor * tab[size_t(leave)][size_t(j)];
                }
            }
        }
        basis[size_t(leave)] = enter;
    }

    // Optimal Phase-I objective is -tab[R][N_tot]
    BigRat opt_obj = -tab[size_t(R)][size_t(N_tot)];
    if (opt_obj.is_zero()) {
        // Feasible Farkas dual y >= 0 found!
        std::vector<BigRat> y(size_t(m), BigRat(0));
        for (int r = 0; r < R; ++r) {
            if (basis[size_t(r)] < m) {
                y[size_t(basis[size_t(r)])] = tab[size_t(r)][size_t(N_tot)];
            }
        }
        // Clear denominators via LCM
        BigInt lcm_den(1);
        for (int i = 0; i < m; ++i) {
            if (!y[size_t(i)].is_zero()) {
                BigInt g = BigInt::gcd(lcm_den, y[size_t(i)].den);
                lcm_den = (lcm_den / g) * y[size_t(i)].den;
            }
        }
        out_Y.assign(size_t(m), BigInt(0));
        for (int i = 0; i < m; ++i) {
            out_Y[size_t(i)] = y[size_t(i)].num * (lcm_den / y[size_t(i)].den);
        }
        return true;
    }

    // Otherwise opt_obj > 0: extract primal rational solution x_star from dual multipliers!
    // In Phase-I, the reduced cost of artificial s_r (col m+r) is 1 - pi_r, where pi is the
    // dual optimal solution satisfying pi^T A_dual <= 0 and pi_{R-1} = opt_obj > 0 (since pi^T rhs = pi_{R-1} = opt_obj).
    // Specifically: for every column i < m, pi^T [A_i; -b_i] <= 0 => (pi_{0..R-2} / pi_{R-1})^T A_i <= b_i!
    BigRat pi_last = BigRat(1) - tab[size_t(R)][size_t(m + R - 1)];
    if (pi_last.is_zero() || pi_last.num.sign < 0) {
        throw std::runtime_error("Unexpected non-positive pi_last in Phase-I dual extraction");
    }
    for (int j = 0; j < NVARS; ++j) out_x_star[size_t(j)] = BigRat(0);
    for (int r = 0; r < R - 1; ++r) {
        BigRat pi_r = BigRat(1) - tab[size_t(R)][size_t(m + r)];
        out_x_star[size_t(active_vars[size_t(r)])] = pi_r / pi_last;
    }
    return false;
}

bool verify_integer_farkas(const std::vector<LinIneq>& sys, const std::vector<BigInt>& Y) {
    if (Y.size() != sys.size()) return false;
    for (const auto& yi : Y) {
        if (yi < BigInt(0)) return false;
    }
    for (int j = 0; j < NVARS; ++j) {
        BigInt sum(0);
        for (size_t i = 0; i < sys.size(); ++i) {
            if (!Y[i].is_zero() && sys[i].a[size_t(j)] != 0) {
                sum = sum + Y[i] * BigInt(sys[i].a[size_t(j)]);
            }
        }
        if (!sum.is_zero()) return false;
    }
    BigInt rhs(0);
    for (size_t i = 0; i < sys.size(); ++i) {
        if (!Y[i].is_zero() && sys[i].b != 0) {
            rhs = rhs + Y[i] * BigInt(sys[i].b);
        }
    }
    return rhs < BigInt(0);
}

// Depth-bounded exact integer branch-and-bound fallback if a system is rationally feasible
// but integer infeasible. Returns true if integer UNSAT proved.
bool prove_integer_unsat_bb(
    std::vector<LinIneq> sys,
    int depth,
    int& nodes_used,
    int& farkas_certs_verified
) {
    if (++nodes_used > 256 || depth > 8) return false;
    std::vector<BigInt> Y;
    std::array<BigRat, NVARS> x_star;
    if (solve_farkas_exact(sys, Y, x_star)) {
        if (!verify_integer_farkas(sys, Y)) {
            throw std::runtime_error("Internal error: Farkas certificate failed independent integer verification");
        }
        ++farkas_certs_verified;
        return true;
    }
    // Check if x_star is integral
    int frac_var = -1;
    for (int j = 0; j < NVARS; ++j) {
        if (!x_star[size_t(j)].is_int()) { frac_var = j; break; }
    }
    if (frac_var < 0) return false; // Genuine integer solution exists!

    // Compute floor(x_star[frac_var]) exactly
    BigRat r = x_star[size_t(frac_var)];
    auto [q_abs, rem_abs] = BigInt::divmod_abs(r.num, r.den);
    BigInt fl = (r.num.sign >= 0) ? q_abs : (rem_abs.is_zero() ? -q_abs : -(q_abs + BigInt(1)));
    // Only branch when floor fits in int64_t
    int64_t fl64 = std::stoll(fl.to_string());

    // Branch 1: x_j <= fl64
    {
        LinIneq cut{};
        cut.a[size_t(frac_var)] = 1;
        cut.b = fl64;
        auto s1 = sys;
        s1.push_back(cut);
        if (!prove_integer_unsat_bb(std::move(s1), depth + 1, nodes_used, farkas_certs_verified)) return false;
    }
    // Branch 2: -x_j <= -(fl64 + 1)  (i.e. x_j >= fl64 + 1)
    {
        LinIneq cut{};
        cut.a[size_t(frac_var)] = -1;
        cut.b = -(fl64 + 1);
        auto s2 = sys;
        s2.push_back(cut);
        if (!prove_integer_unsat_bb(std::move(s2), depth + 1, nodes_used, farkas_certs_verified)) return false;
    }
    return true;
}

// ---------- Parser for Erdos_644_37_44.lean FourTests block ----------
struct KillParam {
    int u_idx = -1;
    int z_branch = -1;
    LinIneq ineq;
};

struct KillTheorem {
    int id = -1;
    std::vector<KillParam> params;
};

std::string trim(const std::string& s) {
    size_t a = 0;
    while (a < s.size() && std::isspace(static_cast<unsigned char>(s[a]))) ++a;
    size_t b = s.size();
    while (b > a && std::isspace(static_cast<unsigned char>(s[b - 1]))) --b;
    return s.substr(a, b - a);
}

int leading_spaces(const std::string& s) {
    int c = 0;
    while (size_t(c) < s.size() && s[size_t(c)] == ' ') ++c;
    return c;
}

struct TreeAuditStats {
    uint64_t rcases_nodes = 0;
    uint64_t leaf_nodes = 0;
    uint64_t covered_raw_combinations = 0; // out of 2^4 * 12^4 = 331,776
    uint64_t leaf_arg_checks = 0;
    uint64_t leaf_arg_mismatches = 0;
    std::map<int, uint64_t> used_kill_counts;
};

// Recursively walks the rcases / exact kill tree of FourTests.impossible.
void walk_tree(
    const std::vector<std::string>& lines,
    size_t& line_idx,
    int expected_col,
    bool is_root,
    std::array<int, 56>& active_branch, // -1 if unsplit, else 0..arity-1
    const std::vector<std::vector<LinIneq>>& canon_U,
    const std::map<int, KillTheorem>& kills,
    TreeAuditStats& st
) {
    if (line_idx >= lines.size()) throw std::runtime_error("Unexpected EOF while walking rcases tree");
    const std::string& raw = lines[line_idx];
    int col = leading_spaces(raw);
    if (col != expected_col) {
        throw std::runtime_error("Indentation mismatch at line " + std::to_string(line_idx + 1) +
                                 ": got " + std::to_string(col) + ", expected " + std::to_string(expected_col));
    }
    std::string body = trim(raw);
    const std::string DOT_UTF8 = "\xc2\xb7";
    if (!is_root) {
        if (body.size() < 3 || body.compare(0, 2, DOT_UTF8) != 0) {
            throw std::runtime_error("Expected bullet '·' at line " + std::to_string(line_idx + 1));
        }
        body = trim(body.substr(2));
    }
    ++line_idx;

    if (body.rfind("rcases ", 0) == 0) {
        ++st.rcases_nodes;
        // Parse: rcases uK with uK | uK | ...
        size_t p_with = body.find(" with ");
        if (p_with == std::string::npos) throw std::runtime_error("Malformed rcases: " + body);
        std::string u_tok = trim(body.substr(7, p_with - 7));
        if (u_tok.size() < 2 || u_tok[0] != 'u') throw std::runtime_error("Bad rcases var: " + u_tok);
        int u_idx = std::stoi(u_tok.substr(1));
        if (u_idx < 0 || u_idx >= 56) throw std::runtime_error("Out-of-range u_idx in rcases");
        if (active_branch[size_t(u_idx)] != -1) throw std::runtime_error("Double-split on u" + std::to_string(u_idx));

        std::string rhs = body.substr(p_with + 6);
        int arity = 1;
        for (char ch : rhs) if (ch == '|') ++arity;
        if (arity != int(canon_U[size_t(u_idx)].size())) {
            throw std::runtime_error("Arity mismatch on u" + std::to_string(u_idx) +
                                     ": got " + std::to_string(arity) +
                                     ", expected " + std::to_string(canon_U[size_t(u_idx)].size()));
        }

        int child_col = is_root ? expected_col : (expected_col + 2);
        for (int b = 0; b < arity; ++b) {
            active_branch[size_t(u_idx)] = b;
            walk_tree(lines, line_idx, child_col, false, active_branch, canon_U, kills, st);
        }
        active_branch[size_t(u_idx)] = -1;
        return;
    }

    if (body.rfind("exact kill", 0) == 0) {
        ++st.leaf_nodes;
        std::istringstream iss(body);
        std::string kw, kname;
        iss >> kw >> kname;
        if (kw != "exact" || kname.rfind("kill", 0) != 0) {
            throw std::runtime_error("Malformed exact kill: " + body);
        }
        int kid = std::stoi(kname.substr(4));
        auto it = kills.find(kid);
        if (it == kills.end()) throw std::runtime_error("Unknown kill theorem: " + kname);
        const KillTheorem& kt = it->second;
        ++st.used_kill_counts[kid];

        std::vector<int> args;
        std::string tok;
        while (iss >> tok) {
            if (tok.size() < 2 || tok[0] != 'u') throw std::runtime_error("Bad leaf arg: " + tok);
            args.push_back(std::stoi(tok.substr(1)));
        }
        if (args.size() != kt.params.size()) {
            throw std::runtime_error("Arg count mismatch for kill" + std::to_string(kid));
        }
        for (size_t i = 0; i < args.size(); ++i) {
            ++st.leaf_arg_checks;
            int u_idx = args[i];
            int br = (canon_U[size_t(u_idx)].size() == 1) ? 0 : active_branch[size_t(u_idx)];
            if (br < 0 || u_idx != kt.params[i].u_idx || br != kt.params[i].z_branch) {
                ++st.leaf_arg_mismatches;
            }
        }

        // Compute combinatorial weight of this leaf across the 8 split disjunctive clauses
        // (u19, u30, u40, u51 of arity 2; u52, u53, u54, u55 of arity 12).
        const int split_ids[8] = {19, 30, 40, 51, 52, 53, 54, 55};
        uint64_t weight = 1;
        for (int sid : split_ids) {
            if (active_branch[size_t(sid)] == -1) {
                weight *= uint64_t(canon_U[size_t(sid)].size());
            }
        }
        st.covered_raw_combinations += weight;
        return;
    }

    throw std::runtime_error("Unexpected line in impossible body: " + body);
}

// ---------- Exact Small-k Dominance & Counterexample Verification ----------
struct ArithSummary {
    bool all_ok = true;
    int first_37_44_strict_over_16_19 = -1;
    int last_37_44_tie_with_16_19 = -1;
    int r7_k4400_efkt = 0;
    int r7_k4400_xiang = 0;
    int r7_k4400_11_13 = 0;
    int r7_k4400_37_44 = 0;
    int r8_first_strict_vs_xiang = -1;
    int r8_last_tie_vs_xiang = -1;
    bool proprdist_cutoffs_exact = true;
    bool counterexample_r15_static_ok = false;
    bool counterexample_r57_pg27_ok = false;
};

int ceil_div(int64_t num, int64_t den) { return int((num + den - 1) / den); }
int floor_div(int64_t num, int64_t den) { return int(num / den); }

ArithSummary check_arithmetic_bounds() {
    ArithSummary a;
    for (int k = 2; k <= 100000; ++k) {
        int b37 = ceil_div(37LL * k, 44);
        int b16 = ceil_div(16LL * k, 19);
        int b59 = ceil_div(59LL * k + 2 * (k % 2), 70);
        int b27 = ceil_div(27LL * k, 32);
        int b11 = floor_div(11LL * k, 13) + 8;
        int b173 = floor_div(173LL * k, 200) + 10;
        int b78 = ceil_div(7LL * k, 8);
        if (b37 > b16 || b16 > b59 || b59 > b27) a.all_ok = false;
        if (b37 > b11 || b37 > b173 || b37 > b78) a.all_ok = false;
        if (b37 < b16 && a.first_37_44_strict_over_16_19 < 0) a.first_37_44_strict_over_16_19 = k;
        if (b37 == b16) a.last_37_44_tie_with_16_19 = k;

        int r8 = floor_div(4LL * k, 5) + 2;
        int r8_x = floor_div(21LL * k, 25) + 2;
        if (r8 > r8_x) a.all_ok = false;
        if (r8 < r8_x && a.r8_first_strict_vs_xiang < 0) a.r8_first_strict_vs_xiang = k;
        if (r8 == r8_x) a.r8_last_tie_vs_xiang = k;
    }
    a.r7_k4400_efkt = ceil_div(7LL * 4400, 8);
    a.r7_k4400_xiang = floor_div(173LL * 4400, 200) + 10;
    a.r7_k4400_11_13 = floor_div(11LL * 4400, 13) + 8;
    a.r7_k4400_37_44 = ceil_div(37LL * 4400, 44);
    if (a.r7_k4400_efkt != 3850 || a.r7_k4400_xiang != 3816 ||
        a.r7_k4400_11_13 != 3731 || a.r7_k4400_37_44 != 3700) {
        a.all_ok = false;
    }

    // Exact PropRDist cutoffs: r=7 -> k>=6; r=8 -> k>=7; r=9 -> k>=9; r=10 -> k>=11
    auto check_cutoff = [&](int r_minus_1, auto bound_fn, int expected_k0) {
        for (int k = 1; k <= 50; ++k) {
            bool ge = (bound_fn(k) >= r_minus_1);
            if ((k >= expected_k0) != ge) a.proprdist_cutoffs_exact = false;
        }
    };
    check_cutoff(6, [](int k) { return ceil_div(37LL * k, 44); }, 6);
    check_cutoff(7, [](int k) { return floor_div(4LL * k, 5) + 2; }, 7);
    check_cutoff(8, [](int k) { return floor_div(11LL * k, 15) + 2; }, 9);
    check_cutoff(9, [](int k) { return floor_div(17LL * k, 25) + 2; }, 11);
    if (!a.proprdist_cutoffs_exact) a.all_ok = false;

    // Exact rational counterexamples to alpha_rat(r) = 36 / (4r + 13):
    // 1. At r=15 (B=12): g(12) = (sqrt(49)-1)/12 = 6/12 = 1/2, while 36/(60+13) = 36/73 < 1/2 (72 < 73)
    a.counterexample_r15_static_ok = (36 * 2 < 73);
    // 2. At r=57 (PG(2,7), q=7): complete-HG LB = 8/49, while 36/(4*57+13) = 36/241 < 8/49 (36*49=1764 < 8*241=1928)
    a.counterexample_r57_pg27_ok = (36 * 49 < 8 * 241);
    if (!a.counterexample_r15_static_ok || !a.counterexample_r57_pg27_ok) a.all_ok = false;
    return a;
}

} // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 3) {
            std::cerr << "Usage: " << argv[0] << " <Erdos_644_37_44.lean> <out_cpp.json>\n";
            return 2;
        }
        std::ifstream in(argv[1]);
        if (!in) throw std::runtime_error("Cannot open Lean file: " + std::string(argv[1]));
        std::vector<std::string> lines;
        std::string line;
        while (std::getline(in, line)) lines.push_back(line);

        auto canon_U = build_canonical_u_table();

        // 1. Parse all kill theorems (kill0..kill291) inside namespace FourTests
        size_t ft_start = 0, imp_start = 0;
        for (size_t i = 0; i < lines.size(); ++i) {
            if (lines[i] == "namespace FourTests") ft_start = i;
            if (ft_start > 0 && lines[i].rfind("theorem impossible ", 0) == 0) {
                imp_start = i;
                break;
            }
        }
        if (ft_start == 0 || imp_start == 0) {
            throw std::runtime_error("Could not locate FourTests / impossible in Lean file");
        }

        std::map<int, KillTheorem> kills;
        uint64_t kill_param_total = 0;
        uint64_t kill_param_algebraic_mismatches = 0;

        for (size_t i = ft_start; i < imp_start; ++i) {
            if (lines[i].rfind("theorem kill", 0) == 0) {
                size_t p_sp = lines[i].find(' ', 12);
                int kid = std::stoi(lines[i].substr(12, p_sp - 12));
                KillTheorem kt;
                kt.id = kid;
                for (size_t j = i + 1; j < imp_start; ++j) {
                    std::string t = trim(lines[j]);
                    if (t == "omega") break;
                    if (!t.empty() && t[0] == '(') {
                        // Format: (u{idx}z{br} : <expr>) ...
                        size_t colon = t.find(':');
                        size_t rp = t.rfind(") : False := by");
                        if (rp == std::string::npos) rp = t.rfind(')');
                        if (colon == std::string::npos || rp == std::string::npos || rp <= colon) {
                            throw std::runtime_error("Malformed kill param at line " + std::to_string(j + 1));
                        }
                        std::string pname = trim(t.substr(1, colon - 1));
                        size_t zpos = pname.find('z');
                        if (pname[0] != 'u' || zpos == std::string::npos) {
                            throw std::runtime_error("Unexpected param name: " + pname);
                        }
                        int uidx = std::stoi(pname.substr(1, zpos - 1));
                        int zbr = std::stoi(pname.substr(zpos + 1));
                        std::string expr_s = trim(t.substr(colon + 1, rp - colon - 1));
                        LinIneq parsed = parse_ineq(expr_s);
                        ++kill_param_total;
                        if (uidx < 0 || uidx >= 56 || zbr < 0 || zbr >= int(canon_U[size_t(uidx)].size()) ||
                            !(parsed == canon_U[size_t(uidx)][size_t(zbr)])) {
                            ++kill_param_algebraic_mismatches;
                        }
                        kt.params.push_back(KillParam{uidx, zbr, parsed});
                    }
                }
                kills[kid] = std::move(kt);
            }
        }

        // 2. Walk the FourTests.impossible rcases tree starting at the opening 'rcases ' line
        size_t tree_start = imp_start;
        while (tree_start < lines.size() && trim(lines[tree_start]).rfind("rcases ", 0) != 0) {
            ++tree_start;
        }
        size_t cursor = tree_start;
        std::array<int, 56> active_branch;
        active_branch.fill(-1);
        TreeAuditStats tst;
        walk_tree(lines, cursor, leading_spaces(lines[tree_start]), true, active_branch, canon_U, kills, tst);

        // Verify next line after tree is '#print axioms impossible' or 'end FourTests'
        bool tree_clean_end = (cursor < lines.size() &&
                               (lines[cursor].rfind("#print axioms impossible", 0) == 0 ||
                                lines[cursor].rfind("end FourTests", 0) == 0));

        // 3. Independently prove integer infeasibility of every USED kill theorem
        int used_total = 0;
        int proved_pure_farkas = 0;
        int proved_integer_bb = 0;
        int failed_kills = 0;
        int total_farkas_certs_verified = 0;
        Sha256 sh_certs;

        for (const auto& [kid, use_cnt] : tst.used_kill_counts) {
            ++used_total;
            const auto& kt = kills.at(kid);
            std::vector<LinIneq> sys;
            sys.reserve(kt.params.size());
            for (const auto& kp : kt.params) sys.push_back(kp.ineq);

            std::vector<BigInt> Y;
            std::array<BigRat, NVARS> x_star;
            if (solve_farkas_exact(sys, Y, x_star)) {
                if (!verify_integer_farkas(sys, Y)) {
                    ++failed_kills;
                } else {
                    ++proved_pure_farkas;
                    ++total_farkas_certs_verified;
                    sh_certs.update_str("k" + std::to_string(kid) + ":F:");
                    for (const auto& yi : Y) sh_certs.update_str(yi.to_string() + ",");
                    sh_certs.update_str("\n");
                }
            } else {
                int bb_nodes = 0;
                int bb_certs = 0;
                if (prove_integer_unsat_bb(sys, 0, bb_nodes, bb_certs)) {
                    ++proved_integer_bb;
                    total_farkas_certs_verified += bb_certs;
                    sh_certs.update_str("k" + std::to_string(kid) + ":BB:" + std::to_string(bb_nodes) + "\n");
                } else {
                    ++failed_kills;
                }
            }
        }

        // 4. Small-k dominance & counterexample verification
        ArithSummary arith = check_arithmetic_bounds();

        // 5. Mandatory failing negative / tamper controls
        // NC1: Drop u1 (44*t >= 37*k) from kill0 -> provably satisfiable (e.g. k=100, t=0, Ap=Bp=10)
        bool nc1_drop_u1_feasible = false;
        {
            const auto& kt0 = kills.at(0);
            std::vector<LinIneq> sys;
            for (const auto& kp : kt0.params) {
                if (kp.u_idx != 1) sys.push_back(kp.ineq);
            }
            std::vector<BigInt> Y;
            std::array<BigRat, NVARS> x_star;
            nc1_drop_u1_feasible = !solve_farkas_exact(sys, Y, x_star);
        }

        // NC2: Tamper Farkas certificate Y[0] += 1 on kill0 -> independent integer checker MUST reject
        bool nc2_tamper_cert_rejected = false;
        {
            const auto& kt0 = kills.at(0);
            std::vector<LinIneq> sys;
            for (const auto& kp : kt0.params) sys.push_back(kp.ineq);
            std::vector<BigInt> Y;
            std::array<BigRat, NVARS> x_star;
            if (solve_farkas_exact(sys, Y, x_star) && verify_integer_farkas(sys, Y)) {
                Y[0] = Y[0] + BigInt(1);
                nc2_tamper_cert_rejected = !verify_integer_farkas(sys, Y);
            }
        }

        // NC3: Tamper one leaf line (drop a branch) -> tree walker MUST throw
        bool nc3_dropped_branch_caught = false;
        {
            auto tampered = lines;
            // Remove the very last leaf line before '#print axioms impossible'
            tampered.erase(tampered.begin() + std::ptrdiff_t(cursor - 1));
            size_t tcur = tree_start;
            std::array<int, 56> ab; ab.fill(-1);
            TreeAuditStats dummy;
            try {
                walk_tree(tampered, tcur, leading_spaces(tampered[tree_start]), true, ab, canon_U, kills, dummy);
                nc3_dropped_branch_caught = (dummy.covered_raw_combinations != 331776ULL);
            } catch (const std::exception&) {
                nc3_dropped_branch_caught = true;
            }
        }

        std::string certs_sha256 = sh_certs.hex_digest();

        bool all_pass =
            (kills.size() == 292) &&
            (kill_param_algebraic_mismatches == 0) &&
            tree_clean_end &&
            (tst.rcases_nodes == 110) &&
            (tst.leaf_nodes == 1101) &&
            (tst.covered_raw_combinations == 331776ULL) &&
            (tst.leaf_arg_mismatches == 0) &&
            (used_total == 243) &&
            (failed_kills == 0) &&
            (proved_pure_farkas + proved_integer_bb == used_total) &&
            arith.all_ok &&
            nc1_drop_u1_feasible &&
            nc2_tamper_cert_rejected &&
            nc3_dropped_branch_caught;

        // Cross-ISA summary digest
        Sha256 sh_all;
        sh_all.update_str("kills=" + std::to_string(kills.size()) +
                          ";params=" + std::to_string(kill_param_total) +
                          ";mism=" + std::to_string(kill_param_algebraic_mismatches) +
                          ";rcases=" + std::to_string(tst.rcases_nodes) +
                          ";leaves=" + std::to_string(tst.leaf_nodes) +
                          ";cov=" + std::to_string(tst.covered_raw_combinations) +
                          ";used=" + std::to_string(used_total) +
                          ";farkas=" + std::to_string(proved_pure_farkas) +
                          ";bb=" + std::to_string(proved_integer_bb) +
                          ";certs=" + certs_sha256 +
                          ";k_strict=" + std::to_string(arith.first_37_44_strict_over_16_19) +
                          ";k_tie=" + std::to_string(arith.last_37_44_tie_with_16_19));
        std::string cross_isa_digest = sh_all.hex_digest();

        std::ofstream out(argv[2]);
        if (!out) throw std::runtime_error("Cannot open output JSON: " + std::string(argv[2]));
        out << "{\n";
        out << "  \"all_pass\": " << (all_pass ? "true" : "false") << ",\n";
        out << "  \"cross_isa_digest\": \"" << cross_isa_digest << "\",\n";
        out << "  \"fourtests_replay\": {\n";
        out << "    \"defined_kill_theorems\": " << kills.size() << ",\n";
        out << "    \"used_kill_theorems\": " << used_total << ",\n";
        out << "    \"unused_kill_theorems\": " << (int(kills.size()) - used_total) << ",\n";
        out << "    \"kill_params_checked\": " << kill_param_total << ",\n";
        out << "    \"kill_param_algebraic_mismatches\": " << kill_param_algebraic_mismatches << ",\n";
        out << "    \"rcases_nodes\": " << tst.rcases_nodes << ",\n";
        out << "    \"leaf_nodes\": " << tst.leaf_nodes << ",\n";
        out << "    \"covered_active_combinations\": " << tst.covered_raw_combinations << ",\n";
        out << "    \"covered_total_with_unused_u9\": " << (tst.covered_raw_combinations * 2ULL) << ",\n";
        out << "    \"leaf_arg_checks\": " << tst.leaf_arg_checks << ",\n";
        out << "    \"leaf_arg_mismatches\": " << tst.leaf_arg_mismatches << ",\n";
        out << "    \"tree_clean_end\": " << (tree_clean_end ? "true" : "false") << ",\n";
        out << "    \"proved_pure_rational_farkas\": " << proved_pure_farkas << ",\n";
        out << "    \"proved_integer_branch_and_bound\": " << proved_integer_bb << ",\n";
        out << "    \"failed_kills\": " << failed_kills << ",\n";
        out << "    \"total_farkas_certs_verified\": " << total_farkas_certs_verified << ",\n";
        out << "    \"farkas_certs_sha256\": \"" << certs_sha256 << "\"\n";
        out << "  },\n";
        out << "  \"arithmetic_bounds\": {\n";
        out << "    \"all_ok\": " << (arith.all_ok ? "true" : "false") << ",\n";
        out << "    \"first_37_44_strict_over_16_19\": " << arith.first_37_44_strict_over_16_19 << ",\n";
        out << "    \"last_37_44_tie_with_16_19\": " << arith.last_37_44_tie_with_16_19 << ",\n";
        out << "    \"r7_k4400_efkt\": " << arith.r7_k4400_efkt << ",\n";
        out << "    \"r7_k4400_xiang\": " << arith.r7_k4400_xiang << ",\n";
        out << "    \"r7_k4400_11_13\": " << arith.r7_k4400_11_13 << ",\n";
        out << "    \"r7_k4400_37_44\": " << arith.r7_k4400_37_44 << ",\n";
        out << "    \"r8_first_strict_vs_xiang\": " << arith.r8_first_strict_vs_xiang << ",\n";
        out << "    \"r8_last_tie_vs_xiang\": " << arith.r8_last_tie_vs_xiang << ",\n";
        out << "    \"proprdist_cutoffs_exact\": " << (arith.proprdist_cutoffs_exact ? "true" : "false") << ",\n";
        out << "    \"counterexample_r15_static_36_73_lt_half\": " << (arith.counterexample_r15_static_ok ? "true" : "false") << ",\n";
        out << "    \"counterexample_r57_pg27_36_241_lt_8_49\": " << (arith.counterexample_r57_pg27_ok ? "true" : "false") << "\n";
        out << "  },\n";
        out << "  \"controls\": {\n";
        out << "    \"nc1_drop_u1_kill0_feasible\": " << (nc1_drop_u1_feasible ? "true" : "false") << ",\n";
        out << "    \"nc2_tamper_farkas_cert_rejected\": " << (nc2_tamper_cert_rejected ? "true" : "false") << ",\n";
        out << "    \"nc3_dropped_branch_caught\": " << (nc3_dropped_branch_caught ? "true" : "false") << "\n";
        out << "  }\n";
        out << "}\n";
        out.close();

        return all_pass ? 0 : 1;
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
}
