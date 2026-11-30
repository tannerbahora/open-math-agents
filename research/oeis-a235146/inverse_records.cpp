#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

// This independent verifier never factors numbers. It works backwards through
// binary reversal, multiplying a possible descendant by every odd cofactor.
using UInt = std::uint32_t;
using Wide = std::uint64_t;

static UInt reverse_bits(UInt n) {
    static const auto reversed_byte = [] {
        std::vector<unsigned> t(256);
        for (unsigned b = 0; b < 256; ++b)
            for (unsigned i = 0; i < 8; ++i) t[b] |= ((b >> i) & 1) << (7 - i);
        return t;
    }();
    unsigned width = 0;
    for (UInt m = n; m; m >>= 1) ++width;
    const UInt all = (reversed_byte[n & 255] << 24)
                   | (reversed_byte[(n >> 8) & 255] << 16)
                   | (reversed_byte[(n >> 16) & 255] << 8)
                   | reversed_byte[n >> 24];
    return all >> (32 - width);
}

static UInt binary_ceiling(UInt inclusive) {
    UInt mask = inclusive;
    for (unsigned shift : {1u, 2u, 4u, 8u, 16u}) mask |= mask >> shift;
    return mask;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: inverse_records MAXIMUM DEPTH\n";
        return 2;
    }
    const UInt top = std::strtoul(argv[1], nullptr, 10);
    const unsigned stages = std::strtoul(argv[2], nullptr, 10);
    if (top < 3 || top >= (UInt(1) << 31) || stages == 0) return 2;
    std::vector<UInt> bounds(stages + 1);
    bounds[stages] = top;
    for (unsigned d = stages; d > 1; --d) bounds[d-1] = binary_ceiling(bounds[d]) / 3;
    const UInt cap = binary_ceiling(top);
    std::vector<bool> composite(cap / 2 + 1);
    composite[0] = true; // 1
    for (UInt p = 3; Wide(p) * p <= cap; p += 2)
        if (!composite[p / 2])
            for (Wide c = Wide(p) * p; c <= cap; c += 2*p) composite[c / 2] = true;

    std::vector<UInt> candidates;
    for (UInt p = 3; p <= bounds[1]; p += 2)
        if (!composite[p / 2] && composite[reverse_bits(p) / 2]) candidates.push_back(p);
    std::cout << "depth,upper_bound,number_of_candidates,minimum,pairs_tested\n";
    std::cout << 1 << ',' << bounds[1] << ',' << candidates.size() << ','
              << (candidates.empty()?0:candidates.front()) << ",0\n";
    for (unsigned d = 2; d <= stages; ++d) {
        const UInt rmax = binary_ceiling(bounds[d]);
        std::vector<UInt> next;
        Wide pairs = 0;
        for (const UInt q : candidates)
            for (Wide r = Wide(3) * q; r <= rmax; r += 2*q) {
                ++pairs;
                const UInt p = reverse_bits(static_cast<UInt>(r));
                if (p <= bounds[d] && !composite[p / 2]) next.push_back(p);
            }
        std::sort(next.begin(), next.end());
        next.erase(std::unique(next.begin(), next.end()), next.end());
        std::cout << d << ',' << bounds[d] << ',' << next.size() << ','
                  << (next.empty()?0:next.front()) << ',' << pairs << '\n';
        candidates.swap(next);
    }
    std::cout << "candidates";
    for (const UInt p : candidates) std::cout << ',' << p;
    std::cout << '\n';
}
