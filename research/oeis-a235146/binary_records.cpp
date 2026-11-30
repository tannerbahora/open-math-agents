#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using UInt = std::uint32_t;
using Count = std::uint64_t;

UInt reverse_binary(UInt n) {
    UInt reversed = 0;
    while (n) {
        reversed = (reversed << 1) | (n & 1U);
        n >>= 1;
    }
    return reversed;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: binary_records EXPONENT (searches 1 <= k < 2^EXPONENT)\n";
        return 2;
    }
    const unsigned exponent = std::strtoul(argv[1], nullptr, 10);
    if (exponent < 4 || exponent > 31) return 2;
    const UInt limit = (UInt(1) << exponent) - 1;
    const std::size_t odd_count = std::size_t(1) << (exponent - 1);
    std::vector<std::uint16_t> smallest(odd_count);
    for (UInt p = 3; Count(p) * p <= limit; p += 2) {
        if (smallest[p / 2]) continue;
        for (Count multiple = Count(p) * p; multiple <= limit; multiple += 2 * p)
            if (!smallest[multiple / 2]) smallest[multiple / 2] = std::uint16_t(p);
    }

    std::vector<unsigned char> prime_depth(odd_count);
    std::vector<Count> prime_counts(32);
    unsigned previous_record = 0;
    std::cout << "depth,minimal_prime,reversed_prime\n";
    for (UInt p = 3; p <= limit; p += 2) {
        if (smallest[p / 2]) continue;
        const UInt rev = reverse_binary(p);
        UInt remaining = rev;
        unsigned depth = 0;
        if (smallest[remaining / 2]) {
            unsigned max_factor_depth = 0;
            while (const UInt divisor = smallest[remaining / 2]) {
                if (divisor >= p) throw std::logic_error("forward dependency");
                max_factor_depth = std::max<unsigned>(max_factor_depth, prime_depth[divisor / 2]);
                remaining /= divisor;
            }
            if (remaining >= p) throw std::logic_error("forward dependency");
            depth = 1 + std::max<unsigned>(max_factor_depth, prime_depth[remaining / 2]);
        }
        prime_depth[p / 2] = static_cast<unsigned char>(depth);
        if (depth >= prime_counts.size()) throw std::overflow_error("depth histogram");
        ++prime_counts[depth];
        if (depth > previous_record) {
            if (depth != previous_record + 1) throw std::logic_error("skipped record");
            std::cout << depth << ',' << p << ',' << rev << '\n' << std::flush;
            previous_record = depth;
        }
    }
    ++prime_counts[0]; // include 2
    std::cout << "upper_limit," << limit << "\nprimes_by_depth";
    for (unsigned d = 0; d <= previous_record; ++d) std::cout << ',' << prime_counts[d];
    std::cout << '\n';
}
