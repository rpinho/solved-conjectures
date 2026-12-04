#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Int = std::int64_t;
constexpr std::array<Int, 3> primes{998244353, 1000000007, 1000000009};

Int power(Int base, Int exponent, Int prime) {
    Int result = 1;
    for (; exponent; exponent /= 2) {
        if (exponent % 2) result = result * base % prime;
        base = base * base % prime;
    }
    return result;
}

Int determinant(int n, int a, int b, int signs, Int prime) {
    std::vector<std::vector<Int>> matrix(n, std::vector<Int>(n));
    for (int row = 0; row < n; ++row) {
        matrix[row][row] = 1;
        for (const auto [shift, flag] : {std::pair{a, 1}, std::pair{b, 2}}) {
            const int raw_column = row + shift;
            const bool negative = bool(signs & flag) != bool((signs & 4) && raw_column >= n);
            matrix[row][raw_column % n] = negative ? prime - 1 : 1;
        }
    }
    Int result = 1;
    for (int col = 0; col < n; ++col) {
        int pivot = col;
        while (pivot < n && !matrix[pivot][col]) ++pivot;
        if (pivot == n) return 0;
        if (pivot != col) {
            std::swap(matrix[pivot], matrix[col]);
            result = prime - result;
        }
        const auto& top = matrix[col];
        result = result * top[col] % prime;
        const Int inverse = power(top[col], prime - 2, prime);
        for (int row = col + 1; row < n; ++row) {
            auto& current = matrix[row];
            if (!current[col]) continue;
            const Int factor = current[col] * inverse % prime;
            for (int j = col + 1; j < n; ++j)
                if (top[j]) current[j] = (current[j] + (prime - factor) * top[j]) % prime;
        }
    }
    return result;
}

Int permanent(int n, int a, int b, Int prime) {
    const int divisor = std::gcd(n, std::gcd(a, b));
    if (divisor > 1)
        return power(permanent(n / divisor, a / divisor, b / divisor, prime), divisor, prime);
    // The all-twist mean keeps only A, B, and winding simultaneously even.
    // The double sign twist removes the determinant factor (-1)^(A+B).
    const Int double_sign = determinant(n, a, b, 3, prime);
    Int sum = 0;
    for (int signs = 0; signs < 8; ++signs)
        sum += signs == 3 ? double_sign : determinant(n, a, b, signs, prime);
    return (sum % prime * power(4, prime - 2, prime) % prime + prime - double_sign) % prime;
}

int main() {
    int n, a, b;
    while (std::cin >> n >> a >> b) {
        if (n < 3 || n > 82 || a < 1 || a >= b || b >= n) return 2;
        std::cout << n << ' ' << a << ' ' << b;
        for (Int prime : primes) std::cout << ' ' << permanent(n, a, b, prime);
        std::cout << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
