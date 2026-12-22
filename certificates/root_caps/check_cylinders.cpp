#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

// An independent set-theoretic check: two Boolean cylinders overlap iff
// neither one's required-present bits contradict the other's absent bits.
// No graph, partition-construction or extraction algorithm is used here.
struct Cube {
    std::array<std::uint64_t, 16> present{}, absent{};
};

bool overlap(const Cube& a, const Cube& b, int words) {
    for (int k = 0; k < words; ++k)
        if ((a.present[k] & b.absent[k]) || (b.present[k] & a.absent[k]))
            return false;
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("Need cylinder input");
    std::ifstream input(argv[1]);
    int edges, words;
    std::size_t count;
    if (!(input >> edges >> count)) throw std::runtime_error("Bad header");
    words = (edges + 63) / 64;
    if (words < 1 || words > 16 || count < 2)
        throw std::runtime_error("Unsupported dimensions");
    std::vector<Cube> cubes(count);
    for (auto& cube : cubes) {
        for (int k = 0; k < words; ++k)
            if (!(input >> cube.present[k])) throw std::runtime_error("Short P");
        for (int k = 0; k < words; ++k)
            if (!(input >> cube.absent[k])) throw std::runtime_error("Short A");
        for (int k = 0; k < words; ++k)
            if (cube.present[k] & cube.absent[k])
                throw std::runtime_error("Empty cylinder");
    }
    std::string extra;
    if (input >> extra) throw std::runtime_error("Trailing input");
    // Negative controls: duplicated and unrestricted cylinders must overlap.
    if (!overlap(cubes[0], cubes[0], words) ||
        !overlap(cubes[0], Cube{}, words))
        throw std::runtime_error("Overlap negative control failed");
    unsigned long long pairs = 0, overlaps = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(+:pairs,overlaps)
    for (std::int64_t i = 0; i < static_cast<std::int64_t>(count); ++i) {
        for (std::size_t j = i + 1; j < count; ++j) {
            ++pairs;
            if (overlap(cubes[i], cubes[j], words)) ++overlaps;
        }
    }
    if (pairs != count * (count - 1) / 2)
        throw std::runtime_error("Pair count mismatch");
    std::cout << "{\"pairs\":" << pairs << ",\"overlaps\":" << overlaps
              << ",\"classes\":" << count << ",\"edges\":" << edges << "}\n";
    return overlaps ? 1 : 0;
}
