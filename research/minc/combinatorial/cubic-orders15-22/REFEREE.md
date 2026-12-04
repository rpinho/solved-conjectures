# Independent referee

**HOLDS.** Claude Sonnet 5.5 independently reconstructed the double suppression, including multiplicity on the marked edge, and the isolated-triple case. The resulting lower bound for a nonbinary matrix is the sum of the preceding-order minima for a cubic board and a board with one specified copy deleted.

In a separate review, Claude Sonnet 5.5 independently reconstructed the bijection between marked cubic boards and deficient boards. It checked the lexicographic orbit-maximality proof and identified the principal coverage risk in the direct search. The comparison keys must include the entries at position zero, while the marked row and column stay fixed in the ordering. The implementation compares the full row from column zero and initializes the tie blocks before processing row zero. Equal prefixes constrain only the next entry in the same block. The two censuses use the common orbit argument on different margin classes and agree on the minimum. The referee's independent code, run locally, gave 69 on the cubic witness and 40 after deletion, in both Ryser and subset DP. It also reproduced 40 by subtracting the complementary minor.

The referee took Voorhoeve's recurrence as a published input. Section 2 defines the full nonnegative integer class, and Lemma 2 covers both types of deficient row, including an entry of two. The recurrence therefore applies when a suppression produces parallel edges or disconnected cores. [Voorhoeve, §2](https://ir.cwi.nl/pub/6832/6832D.pdf).

For the circulant comparisons, Claude Sonnet 5.5 independently supplied the adaptive matching enumeration. It verified every row and column sum and reproduced all eight exact witness values and all eight circulant minima. Its only local code change replaced a GCC-specific aggregate header with standard C++17 headers. The other two replays exhaust all normalized supports without affine pruning. [Independent replay](sonnet-exact.txt).

The result establishes strict separation at the eight stated orders. The displayed binary witness values are upper bounds on the unrestricted minimum. The nonbinary column gives certified lower bounds.
