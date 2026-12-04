// Independent Ryser replay of explicit witnesses and across all circulants.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Int = std::int64_t;

Mask rotate(Mask mask, int distance, int order) {
    return ((mask << distance) | (mask >> (order - distance)))
        & ((Mask{1} << order) - 1);
}

struct SubsetOrbit {
    Mask representative;
    Int signed_size;
};

std::vector<SubsetOrbit> subset_orbits(int order) {
    const Mask limit = Mask{1} << order;
    std::vector<bool> seen(limit);
    std::vector<SubsetOrbit> orbits;
    for (Mask subset = 0; subset < limit; ++subset) {
        if (seen[subset]) continue;
        Mask image = subset;
        Int size = 0;
        do {
            seen[image] = true;
            ++size;
            image = rotate(image, 1, order);
        } while (image != subset);
        orbits.push_back({subset, ((order - __builtin_popcount(subset)) % 2) ? -size : size});
    }
    return orbits;
}

Int circulant(const std::vector<SubsetOrbit>& orbits, int order, int a, int b) {
    const Mask full = (Mask{1} << order) - 1;
    std::array<Int, 23> powers_of_three{1};
    for (int i = 1; i <= order; ++i) powers_of_three[i] = 3 * powers_of_three[i - 1];
    Int sum = 0;
    for (const auto& [columns, signed_size] : orbits) {
        const Mask second = rotate(columns, a, order);
        const Mask third = rotate(columns, b, order);
        if ((columns | second | third) != full) continue;
        const Mask all_three = columns & second & third;
        const Mask exactly_two = ((columns & second) | (third & (columns | second))) ^ all_three;
        sum += signed_size * powers_of_three[__builtin_popcount(all_three)]
             * (Int{1} << __builtin_popcount(exactly_two));
    }
    return sum;
}

Int ryser(std::vector<Mask> rows, int order) {
    const Mask limit = Mask{1} << order;
    Int sum = 0;
    for (Mask columns = 0; columns < limit; ++columns) {
        Int product = 1;
        for (Mask row : rows) product *= __builtin_popcount(row & columns);
        sum += (order - __builtin_popcount(columns)) % 2 ? -product : product;
    }
    return sum;
}

int main() {
    std::string type;
    int order;
    Int claimed;
    int checked = 0;
    while (std::cin >> type >> order >> claimed) {
        if (order < 3 || order > 22) return 1;
        if (type == "witness") {
            std::vector<Mask> rows(order);
            std::vector<int> degrees(order);
            for (Mask& row : rows) {
                if (!(std::cin >> row) || row >= (Mask{1} << order)
                    || __builtin_popcount(row) != 3) return 1;
                for (int col = 0; col < order; ++col) degrees[col] += (row >> col) & 1;
            }
            for (int degree : degrees)
                if (degree != 3) return 1;
            if (ryser(rows, order) != claimed) return 1;
            std::cout << "witness " << order << ' ' << claimed << " passed\n";
        } else if (type == "circulant") {
            int zero, a, b;
            if (!(std::cin >> zero >> a >> b) || zero != 0 || a < 1 || a >= b || b >= order)
                return 1;
            const auto orbits = subset_orbits(order);
            if (circulant(orbits, order, a, b) != claimed) return 1;
            for (int first = 1; first < order; ++first)
                for (int second = first + 1; second < order; ++second)
                    if (circulant(orbits, order, first, second) < claimed) return 1;
            std::cout << "circulant " << order << ' ' << claimed << " passed\n";
        } else {
            return 1;
        }
        ++checked;
    }
    return checked > 0 && std::cin.eof() ? 0 : 1;
}
