// Exhaust the two-insertion lemma, using equality patterns rather than
// bounding the ground set in advance. C++20. No external libraries.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
using Bits = std::uint32_t;
using Count = std::uint64_t;
constexpr Bits U = 15, T = 30, S = 45;   // 0123, 1234, 0235
constexpr Bits four = 1u << 4, five = 1u << 5;
constexpr Bits pairs[6] = {6, 10, 12, 5, 9, 12}; // 12 13 23 | 02 03 23
constexpr Bits low(Bits a) { return a & (0u - a); }
constexpr bool touch(Bits a, Bits b) { return std::popcount(a & b) >= 3; }
constexpr bool live(Bits a) { return !touch(a,T) && !touch(a,S); }

struct Menu {
    Bits row = 0;
    Bits option[3] = {};
    int size = 0;
};
enum Type { Ordinary, Short, Book };
Menu rows[6];
Bits chosen[6];
Count cases[3][7], shared[3][7];

bool select_options(int i, int n) {
    if (i < 0 || i > n || n > 6) throw std::out_of_range("invalid slot range");
    if (i == n) return true;
    if (i >= 6) throw std::out_of_range("invalid row index");
    const auto& menu = rows[i];
    for (int j = 0; j < menu.size; ++j) {
        const Bits q = menu.option[j];
        if (!live(q)) continue;
        bool possible = true;
        for (int k = 0; k < i; ++k)
            if (touch(q, chosen[k])) possible = false;
        if (possible) {
            chosen[i] = q;
            if (select_options(i + 1, n)) return true;
        }
    }
    return false;
}

bool legal_option(Bits q, int n) {
    if (touch(q,U)) return false;
    for (int i = 0; i < n; ++i)
        if (touch(q,rows[i].row)) return false;
    return true;
}
bool legal_row(Bits v, int n) {
    if (touch(v,U)) return false;
    for (int i = 0; i < n; ++i) {
        if (touch(v,rows[i].row)) return false;
        for (int j = 0; j < rows[i].size; ++j)
            if (touch(v,rows[i].option[j])) return false;
    }
    return true;
}

// The next fresh symbol is a one-hot mask. At most thirteen names beyond
// 0..5 are needed (six fourth points, six tips and a second book tip).
void visit(int slot, int n, Bits fresh, bool joint, Type kind) {
    if (slot == 6) {
        if (!select_options(0,n)) {
            for (int i = 0; i < n; ++i) {
                std::cerr << "row mask " << rows[i].row << " options";
                for (int j = 0; j < rows[i].size; ++j)
                    std::cerr << ' ' << rows[i].option[j];
                std::cerr << '\n';
            }
            throw std::runtime_error("unselectable configuration");
        }
        ++cases[kind][n];
        if (joint) ++shared[kind][n];
        return;
    }
    visit(slot + 1, n, fresh, joint, kind); // empty slot
    if (slot == 5 && joint) return;
    const Bits target = slot < 3 ? T : S;
    const Bits face = pairs[slot] | (slot < 3 ? four : five);
    for (Bits x = 1; x <= fresh; x <<= 1) {
        if ((x & (U | target)) != 0) continue;
        if (slot == 5 && x == four) continue;  // 2345 goes on the T side
        const Bits v = face | x;
        if (!legal_row(v,n)) continue;
        const Bits next = std::max(fresh,x << 1);
        const bool shared_row = touch(v,T) && touch(v,S);
        const bool now = joint || shared_row;

        // A common tip and either all three or two distinct deletions.
        for (Bits y = 1; y <= next; y <<= 1) {
            if (y & (target | v)) continue;
            for (Bits d = face; d; d = (d - 1) & face) {
                const int size = std::popcount(d);
                if (size != 3 && !(kind == Ordinary && size == 2)) continue;
                Menu q;
                q.row = v;
                for (Bits left = d; left; left &= left-1) {
                    const Bits a = (v ^ low(left)) | y;
                    if (!legal_option(a,n)) break;
                    q.option[q.size++] = a;
                }
                if (q.size != size) continue;
                if (size == 2 && shared_row &&
                    !live(q.option[0]) && !live(q.option[1])) continue;
                rows[n] = q;
                visit(slot + 1, n + 1, std::max(next,y << 1), now,
                      size == 2 ? Short : kind);
            }
        }

        if (kind != Ordinary) continue;
        // A book has a common deletion and two different tips. They are
        // read in order, even though interchanging them gives the same menu.
        for (Bits d = face; d; d &= d-1) {
            const Bits base = v ^ low(d);
            if (touch(base,T) || touch(base,S)) continue;
            for (Bits a = 1; a <= next; a <<= 1) {
                if ((a & v) || !legal_option(base|a,n)) continue;
                const Bits next_a = std::max(next,a << 1);
                for (Bits b = 1; b <= next_a; b <<= 1) {
                    if ((b & (v|a)) || !legal_option(base|b,n)) continue;
                    if (!live(base|a) && !live(base|b)) continue;
                    rows[n] = Menu{v,{base|a,base|b,0},2};
                    visit(slot+1,n+1,std::max(next_a,b << 1),now,Book);
                }
            }
        }
    }
}

void controls() {
    if (!select_options(6,6)) throw std::runtime_error("terminal slot");
    auto reject = [](int i, int n) {
        try { select_options(i,n); }
        catch (const std::out_of_range&) { return; }
        throw std::runtime_error("bad range accepted");
    };
    reject(-1,1);
    reject(3,2);
    reject(6,7);
    // Two short rows, all four options contain 267.
    rows[0] = Menu{92, {212,204,0}, 2};  // 2346: 2467, 2367
    rows[1] = Menu{101,{228,197,0}, 2}; // 0256: 2567, 0267
    if (select_options(0,2)) throw std::runtime_error("two-short control");
    rows[0].option[2] = 216;             // 3467
    rows[0].size = 3;
    if (!select_options(0,2)) throw std::runtime_error("restored option");
    rows[0] = Menu{92,{28|128,0,0},1};   // 2347 touches T
    if (select_options(0,1)) throw std::runtime_error("forbidden target T");
    rows[0] = Menu{108,{44|128,0,0},1};  // 2357 touches S
    if (select_options(0,1)) throw std::runtime_error("forbidden target S");
}
} // namespace

int main() {
    controls();
    visit(0,0,1u<<6,false,Ordinary);
    std::cout << "slots: rows ordinary short book shared-ordinary shared-short shared-book\n";
    for (int n = 0; n <= 6; ++n) {
        std::cout << "slots: " << n;
        for (auto& line : cases) std::cout << ' ' << line[n];
        for (auto& line : shared) std::cout << ' ' << line[n];
        std::cout << '\n';
    }
}
