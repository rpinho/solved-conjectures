# Independent exact checks

A separate C++ checker enumerated matrices by residual row and column margins, then identified eligible components directly from the nonunit entries. It counted weighted matchings by column masks and canonicalized attaining matrices by row permutations and column sorting.

At order five it visited all 2,224,955 labeled matrices of margin four. Of the nonbinary matrices, 2,825 were in the eligible class. Every such matrix strictly exceeded the binary value at all matching sizes from two through five. The first nonbinary profile was $(131,328,278,48)$, compared with the binary profile $(130,320,265,44)$. Each of the first three minima had one row-and-column orbit. There were three permanent minimizer orbits. The 600 local instances with no strict switch all had two doubles sharing their active line and permanent 48.

At order six, restricting total excess to at most three, the same checker visited 3,211,020 labeled matrices of margin five. The 71,100 nonbinary eligible boards strictly exceeded the binary profile and every eligible oriented component had a strict switch. The excess cap is part of the order-six coverage.
