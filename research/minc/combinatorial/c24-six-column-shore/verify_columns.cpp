// Independently enumerate boundary profiles by filling columns, not rows.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>

using Triple = std::array<int, 3>;
constexpr Triple parts[] = {{0,0,0},{0,0,1},{0,1,0},{0,1,1},{0,1,2}};

struct ColumnSearch {
    int n;
    Triple ports;
    std::vector<int> deficits;
    std::vector<int> options;
    std::vector<std::vector<int>> subsets;
    std::vector<std::vector<int>> matchings;
    std::set<Triple> profiles;

    ColumnSearch(int n, Triple ports)
      : n(n), ports(ports), deficits(n+1,3), subsets(n+2),
        matchings(n+1,std::vector<int>(1 << (n+1))) {
        for (int row : ports) --deficits[row];
        for (int mask = 0; mask < (1 << (n+1)); ++mask) {
            int size = __builtin_popcount(unsigned(mask));
            subsets[size].push_back(mask);
            if (size == 3) options.push_back(mask);
        }
        matchings[0][0] = 1;
        int first_free_row = *std::max_element(ports.begin(), ports.end())+1;
        int equal_rows = ((1 << n) - 1) & ~((1 << first_free_row) - 1);
        next_column(0, (1 << (n+1))-1, equal_rows);
    }

    void next_column(int j, int max_mask, int equal_rows) {
        if (j == n) {
            Triple result{};
            for (int i = 0; i != 3; ++i)
                result[i] = matchings[n][((1 << (n+1))-1) ^ (1 << ports[i])];
            profiles.insert(result);
            return;
        }
        int must_omit = 0, must_use = 0;
        for (int i = 0; i <= n; ++i) {
            if (deficits[i] == 0) must_omit |= 1 << i;
            if (deficits[i] == n-j) must_use |= 1 << i;
        }
        for (int mask : options) {
            if (mask > max_mask) break;
            if ((mask & must_omit) || (mask & must_use) != must_use) continue;
            if (mask & ~(mask >> 1) & equal_rows) continue;
            for (int i = 0; i <= n; ++i) deficits[i] -= (mask >> i) & 1;
            auto& child = matchings[j+1];
            for (int matched : subsets[j+1]) {
                int ways = 0;
                for (int choices = matched & mask; choices; choices &= choices-1)
                    ways += matchings[j][matched ^ (choices & -choices)];
                child[matched] = ways;
            }
            next_column(j+1, mask, equal_rows & ~(mask ^ (mask >> 1)));
            for (int i = 0; i <= n; ++i) deficits[i] += (mask >> i) & 1;
        }
    }
};

int main() {
    for (int n = 2; n <= 9; ++n) {
        std::set<Triple> all;
        std::cout << "columns " << n << '\n';
        for (Triple ports : parts) {
            ColumnSearch search(n, ports);
            std::cout << "  profiles " << search.profiles.size() << '\n';
            all.insert(search.profiles.begin(), search.profiles.end());
        }
        std::cout << "  far (0,1,2):";
        for (Triple profile : all) {
            bool dominated = false;
            for (Triple other : all) {
                if (other == profile) break;
                if (other[0] <= profile[0] && other[1] <= profile[1] && other[2] <= profile[2]) {
                    dominated = true;
                    break;
                }
            }
            if (!dominated) std::cout << " (" << profile[0] << ',' << profile[1] << ',' << profile[2] << ')';
        }
        std::cout << '\n';
    }
}
