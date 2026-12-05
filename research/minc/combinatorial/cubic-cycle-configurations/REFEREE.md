# Independent review

**HOLDS.** Claude Sonnet 5.5 independently reconstructed the matching bijection, the count across the four labeled deletions, and the use of one surviving path per child. It checked that paths may share a row or a suffix, including cases where distinct labels produce identical child matrices. The label itself determines which term in the four-child sum can be strengthened.

For two four-cycles the distinct-label condition follows from simplicity of the core. In a multigraph, distinct length-three paths can differ only at the last edge and use the same second label. They would then strengthen only one child. For longer cycles the stated suffix and distinct-label conditions are required.

The exact small-board replay tested 1,868 deficient boards and 22,882 selections of distinct labels. Two separate integer counters, using residual branching and complementary matching counts, agreed on all eight witness permanents. An iterative rational replay checked the rounded bounds against a separate recursive implementation.

Claude Opus 5.5 separately reconstructed the label argument and verified the component boundary calculation under 3-edge-connectivity. Its tightest comparison was the order-59 configuration with cycle lengths four, eight, twelve and fourteen. The lower bound rounds down to 140,838,691, which exceeds the witness by 1,559. Both exact arithmetic replays reproduced this comparison. The distance bound used in the children applies to integer boards with parallel edges.
